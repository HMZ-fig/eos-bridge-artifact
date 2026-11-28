# Native Rights and the Cost of Cross-Chain Settlement

## Abstract

At 1,000 orders, individual claims consumed about 99.9% of the measured target EVM gas in cross-chain settlement, even with a succinct batch proof. Stacking a Groth16 batch-relation proof on an already light-client-authenticated source summary increased target gas at every tested workload, including recipient grouping, while leaving the dominant per-order claim work intact. Succinct consensus verification, as in zkBridge, and aggregation without an authenticated final summary are separate settings. Preserving native settlement rights introduces a separate cost. A downstream failure may be final while the source still waits for an intermediate acknowledgment, and paying early leaves both unrelated redemption claims and the liquidity provider's original withdrawal right intact. We formalize the evidence required at the release cut, derive a tight dual-order reserve under the specified withdrawal rights, and characterize repeated verification at a fixed acknowledgment interface. A source audit of 12 production bridge implementations shows where these distinctions matter. A cold replay of our reference implementation exercised dynamic source consensus, protected release, and native asset transfers. In a matched ordinary delivery, stock IBC and Packet Forward Middleware provide a receipt-level comparison for the normal-path work required by early-exit protection. Together, the bounds and measurements identify what an optimization can remove while preserving the original settlement service.

## 1. Introduction

Once a source ledger authenticates the payout mapping, a destination can verify that commitment and pay users directly against it. Adding a succinct proof seems attractive when raw recomputation is expensive, but the useful comparator in this setting is an authenticated summary. At every workload we tested, the summary used less target Ethereum Virtual Machine (EVM) gas than the Groth16 arm. At 1,000 orders, individual claims accounted for about 99.9% of successful target-stage gas in both arms. The Groth16 arm stacks a batch-relation proof on an already light-client-authenticated source summary, adding commitment cost while leaving the dominant per-order claim work intact. Section 7.1 treats succinct consensus verification such as zkBridge and aggregation across sources without an authenticated final summary as separate settings. Off-chain relaying changes when evidence can arrive, but an observed fact still has to meet the receiving ledger's native authorization rules.

Consider a payment that travels from $L_A$ through $L_B$ and $L_C$ to $L_D$. The destination records a final application error, and $L_B$ stops producing blocks before writing the acknowledgment (ACK) that $L_A$ expects. In stock Inter-Blockchain Communication (IBC) with Packet Forward Middleware (PFM), each forwarder waits for its child before writing the parent ACK. A relayer can deliver evidence of the error on $L_D$ without establishing the missing ACK from $L_B$. A bridge that releases funds at $L_A$ on the strength of the downstream evidence creates a redeemable claim before the ordinary recovery has replenished the pool at $L_B$. It must fund that claim while preserving unrelated redemptions and the original right of each liquidity provider (LP) to withdraw when eligible. An operator can reduce the competition for backing by delaying withdrawal or dropping a redemption, but then it offers a different settlement service. [IBC](#ref-ibc) · [Packet Forward Middleware](#ref-pfm)

The example separates three costs that a single verification benchmark can obscure. The decision cut must expose enough evidence to distinguish a settled right from a live one. Reserves must cover the legal order in which redemptions and LP withdrawals can occur. At the point of execution, unchanged writers may repeat checks, and the destination still has to record and transfer each individual payout. We study these costs through four contributions.

1. **Formal bounds.** We characterize safe release from an authenticated observation, show when two native claims force a reserve equal to their sum, and derive a tight call count for a fixed ACK verifier.
2. **Production source audit.** We examine 12 bridge implementations, check selected public histories, and use the resulting predicates in a read-only admission checker.
3. **Native reference implementation.** EOS-Bridge combines source consensus authentication and protected early exit with shared one-shot settlement. A cold replay exercises fresh native state, real proofs, and actual payouts.
4. **Receipt-level evaluation.** We compare authenticated summaries, raw recomputation, and Groth16 through settlement, and quantify the normal-path overhead of protection for one matched stock delivery under explicit allocation rules.

## 2. Model, threat assumptions, and scope

### 2.1 Native actions and the decision cut

A *native menu* preserves normal fulfillment, ordinary ACK or timeout recovery, redemption of unrelated claims in each allowed order, and legitimate renewal or retry. Preservation means that every action available at a corresponding legal continuation remains available under its original preconditions. A candidate can add an authorized branch, with its writers, evidence and capital counted in the comparison. An original right is keyed by issuer, origin, destination, asset, serial, policy epoch, and program identity. A later sequence number or a different channel does not settle a right under its original key.

A *decision cut* consists of a reachable prefix and the evidence the acting role can authenticate at that point. The state transition, finalized commitment, witness delivery, and acceptance at the acting ledger can occur at distinct cuts. A timeout based on nonreceipt needs the original receipt key and a positive deadline that has elapsed according to the receiving protocol's finality and state conventions. The commitment must cover the state that contains the queried fact.

### 2.2 Threat model and comparison budget

Domains commit local transitions atomically and communicate asynchronously. Relayers can delay, reorder, replay, or withhold evidence, and an intermediate domain can be silent indefinitely. We assume the participating ledgers' applicable finality, the client's authenticated starting state, and cryptographic soundness. An LP may attempt to withdraw at any authorized opportunity. At each cut, the assets already available must cover the legal withdrawals and settlements.

We hold fixed the comparison budget

$$
\beta = (\mathrm{Prog},\mathrm{Auth},\mathrm{Obs},\mathrm{Root},\mathrm{Relay},\mathrm{Store},\mathrm{Capital},\mathrm{Schedule},\mathrm{Menu},\mathrm{TCB}).
$$

`Prog` fixes code, callbacks and key semantics. `Auth` fixes writers, principals and delegation, and `Obs` specifies what the deciding actor can read. `Root` records the trusted anchors and update rules, while `Relay` records how evidence can reach the actor. `Store` captures durable records and pruning. `Capital` identifies usable funds, owners, and release conditions. `Schedule` sets atomic boundaries, interleavings, silence, and access to a global writable ledger or witness network. `Menu` records the rights still owed, and `TCB` specifies the consensus, cryptography, and runtime that enforce them. For example, stock PFM waits for the original ACK, whereas Blitz and AC3WN give their participants additional shared information under different service contracts. [Blitz](#ref-blitz) · [AC3WN](#ref-ac3wn)

### 2.3 Scope and Non-Goals

Our results concern deterministic, worst-case settlement with no free money creation, under the stated authority and native menu. The reference system implements a fixed quantity policy, which we call Policy Q, on a contract-capable destination. Policy X models exclusive control and remains formal. The implementation does not exercise a live application-policy switch, revisited routes, bidirectional netting, or a scriptless destination. The production audit studies pinned code and selected historical records. The experiments measure local receipt costs, and the stock control matches one ordinary cash delivery. Section 7.3 gives the remaining limits on inference.

## 3. Evidence, capital, and execution

### 3.1 Observations and native rights

**Definition 1 (Observation and obligation).** Evidence consists of authenticated roots, messages, receipts, certificates and configuration facts. For an observation $O$ at a decision cut, let $S(O)$ be a nonempty finite support of residual obligations. A sound support includes the residual of every compatible legal continuation, and an attainable support associates each of its values with a compatible history. For a quantity obligation, $E$ is original escrow, $\Omega$ is the amount already accounted against it, and $R$ is cumulative release. For an exclusive obligation, a complete migration identity and terminal evidence determine which domain can exercise the right and when the corresponding history can be pruned. BridgeCore records events as typed data and represents a valid finite execution from an explicit initial state.

A new fact can shrink $S(O)$ only when it rules out a legal continuation. This is why an authenticated packet outcome may still leave an application obligation outstanding.

**Definition 2 (Protected escrow).** Let $m>0$ be the order size and $L\ge0$ the aggregate unrelated redemption claim. The redemption pool $r$ holds accessible backing. The in-flight pool $q$ supplies replacement only after actual same-asset movement into $r$. Independent protection $K_{\mathrm{prot}}$ is owned by the LP, whose native withdrawal must be honored as soon as eligible. A one-shot authority is a local atomic transition that consumes the original entitlement when it pays.

The reachable balance pays for all claims sharing a prefix. A change in who gets to withdraw, or when $q$ can enter $r$, changes the relevant capital constraint.

**Theorem 1 (Safe local release).** Given a sound and attainable $S(O)$, cumulative release $R$ preserves quantity solvency for every compatible continuation if and only if
$$
\Omega + R + \max S(O) \le E.
$$
Moreover, if two reachable prefixes produce the same observation but release would be unsafe in one and required by the native menu in the other, no deterministic rule on that observation meets both requirements.

Attainability supplies a legal prefix witnessing the maximum. Soundness covers every compatible continuation for sufficiency. Omitting a residual makes the support an invalid input to the result. The separation follows because the deterministic rule must return the same decision on both prefixes. An enriched authenticated observation can distinguish them.

BridgeCore checks five concrete observation pairs. A local timeout can hide whether the destination activated or canceled the attempt. A later or cross-channel receipt can hide receipt of the old packet. An expired certificate can hide a valid renewal followed by minting. A current governance block can hide whether old approval survives. In the cutoff pair, the deadline is visible but the clock is omitted. The bit `clock < deadline` separates the before-cutoff and at-cutoff prefixes. These witnesses compare the specified projections. For quantity obligations, discrete fills can also change the feasible residual because payouts use cumulative integer rounding.

### 3.2 Reserve and coordination

**Theorem 2 (Single-order reserve and withdrawal).** Consider the asynchronous shared-pool class with no global writable ledger or witness chain. Before real replacement, general backing, including unrelated claims already paid, is at most $L$. At any reachable cut, locked protection is at most $K_{\mathrm{prot}}$ less cumulative LP withdrawals. A silent early-settled cut is reachable before replacement, and early-settled cuts and active cuts with a live right must cover $L+m$. Then $K_{\mathrm{prot}}\ge m$. At equality, every reachable active cut before replacement or irreversible extinction has zero LP withdrawal.

The reachable early-settled cut requires solvency before replacement, giving the lower bound. In any active cut with a live right and tight protection, a positive withdrawal would break the same inequality. Actual replacement or authenticated extinction removes a premise.

**Theorem 3 (Mutual exclusion and a matching construction).** If two entries each pay $m>0$ on the same entitlement and a reachable prefix enables the fast entry followed by the slow entry, that execution pays more than $m$. In the matching single-order transition system, one atomic source guard prevents both entries from paying. In every finite execution, source refunds plus destination fulfillment are at most $m$, outstanding unrelated claims remain covered by $r$, and a failed destination state has enough $r$ and locked protection to cover the remaining $L$ plus $m$. LP balances are conserved and recorded escrow equals $r+q$. This system attains $K_{\mathrm{prot}}=m$ in the class of Theorem 2.

Appending both enabled entries proves the conditional lower bound. The guard is sufficient in the stated transition system by induction. Its execution witnesses cover silent early release, late release after replacement and LP withdrawal, ordinary recovery preceding a late attempt, and normal success.

A separate weak-error witness pays $m$ at the source and $m$ downstream because admitting the proof leaves the downstream right live. The modeled proof predicate checks finality, irreversible extinction, and the specified amount. Its proof record carries a complete key and a typed positive deadline. In the modeled frontier, stock PFM gives up silent early settlement, Blitz uses a global writable ledger, AC3WN uses a global witness network, and Atomic Transfer Graphs (ATG) change the menu. Among these five encoded points, the matching construction alone retains all four target properties: no global writable ledger, no global witness chain, the native menu, and silent early settlement. The comparison holds for the encoded choices, each with its own rights and authority. [Blitz](#ref-blitz) · [AC3WN](#ref-ac3wn) · [ATG](#ref-atg)

**Theorem 4 (Fixed ACK schedule).** A successful atomic batch must authenticate $K$ distinct ACK facts. Its uncached verifier checks one fact per call, live items in $\mathcal{L}$ run the unchanged stock writer with its mandatory verification, and spent items take a no-op branch that verifies nothing remotely. A policy requires the facts in $\mathcal{P}$ to be authenticated before any stock writer is called. If authenticated reads and the writer's actual view agree in the rollback frame, the minimum number of complete verification calls is $K+|\mathcal{L}\cap\mathcal{P}|$.

Each live prechecked fact needs both its precheck and its in-writer check. A schedule attains the bound by prechecking $\mathcal{P}$, running the original writer order, and explicitly checking spent facts outside $\mathcal{P}$ as needed. A reusable ticket or multi-fact verifier changes the interface that forces repetition. This theorem counts complete calls and supplies no conversion to gas.

### 3.3 Dual orders and joint resource cuts

**Proposition 1 (Dual-order reserve).** Fix two independently signed orders of sizes $m_1,m_2$, a shared redemption pool, and per-order LP withdrawal immediately after actual replacement. For the fixed Error-only early entry with zero retries, assume the legal asynchronous prefix in which both refunds can redeem before either order replaces. The tight protection is $m_1+m_2$. The same bound holds if at most one order can exit early, provided either order can be the unique early exit from the same observed cut and the other can replace, pay its LP, take its standard refund, and redeem before the early order replaces.

Let $a$ be independent initial backing, $P$ extra protection, $Y_0$ redemptions against $a$, and $R_i,Y_i,W_i$ respectively actual replacement, redemption against the source refund, and LP withdrawal for order $i$. The physical balance is
$$
r=a+P-Y_0+\sum_i(R_i-Y_i-W_i).
$$
When $Y_0=a$ and both refunds redeem before either replenishment, $r\ge0$ requires $P\ge m_1+m_2$. In the at-most-one-early-exit prefix, replacement funds leave the pool through the other LP's immediate withdrawal. The other user's ordinary redemption remains live and can therefore draw on the reserve before the early order replaces. Allocation of $m_i$ per order before enabling early release attains the bound. Before replacement, early LP withdrawal at tight backing requires authenticated exclusion of past and future unbacked redemption liability. A final nonreceipt at the original deadline can supply that exclusion when only an actual destination Error can authorize the early refund and the corresponding receipt would persist. Delaying the native withdrawal or choosing a different legal interleaving changes the premise.

**Proposition 2 (Authority-conditioned resource cut).** Fix an initial cut below the payout threshold, capital cap $\bar p$, deadline $h$, and net charge cap $\bar g$. Cover every eligible threshold-crossing branch $j$ and every feasible set $I$ of positive resource sources before its guard, including lawful delegation, caching, combined transactions and allowed environment inputs. Let $p_j$ be required capital, $F_j(I)$ a lower bound on mandatory net charges, $c_k$ the initial finite resource, $u_{ik}$ a cumulative upper bound on its increases from source $i$, and $m_{jk}$ the guard requirement. A successful payment has an admissible pair $(j,I)$ such that $p_j\le\bar p$, $F_j(I)\le\bar g$, and $m_{jk}\le c_k+\sum_{i\in I}u_{ik}$ for every finite resource in its guard.

The observed payment determines a branch, while its prefix attributes each increase and charges each mandatory effect once. Unresolved authorized sources must stay in the cover, and required net charges must account for refunds. A feasible pair still needs an execution witness.

For the measured ordinary direct-signer fixture, the qualifying early branch has a lower bound of 119,877 SDK gas. The recorded waiting path uses 114,994, leaving a gap of 4,883. This exclusion fixes the writer, signer accounting, reserve cap and external progress. In the audited Stargate path the same reasoning concerns finite path credit. A transfer of funds into a pool cannot create the required credit if the authorized sources of that credit are excluded.

**Summary of formal results.**

| Result | Fixed interface or rights | Bound or separation | Tightness or witness | Mechanization |
|---|---|---|---|---|
| Theorem 1 | Deterministic release at an authenticated cut | $\Omega+R+\max S(O)\le E$ and no release rule for the indistinguishable pair | Attained maximum, concrete observation pairs | BridgeCore, Lean 4 |
| Theorem 2 | Silent early settlement, conserved backing, unrelated redemptions | $K_{\mathrm{prot}}\ge m$ and no eligible early withdrawal while the right remains live at equality | Matching system in Theorem 3 | BridgeCore, Lean 4 |
| Theorem 3 | Two full payments on one right, one atomic guard in the construction | Reachable overpayment without mutual exclusion, finite-execution safety with the guard | Early and late executions, projected design frontier | BridgeCore, Lean 4 |
| Theorem 4 | Single-fact uncached verifier and unchanged ACK writer | $K+\lvert\mathcal{L}\cap\mathcal{P}\rvert$ complete calls | Constructive schedule | Separate Lean 4 development |
| Proposition 1 | Shared pool, saturated dual-order prefix, immediate LP withdrawal | $m_1+m_2$ protection | Per-order allocation | Analytical |
| Proposition 2 | Covered authority, increments, deadline, and mandatory charges | Exclusion of infeasible joint resource budgets | Necessary conditions, native examples | Analytical |

The formal build used Lean 4.36.0-rc2 and compiled 11 modules from zero prebuilt module objects, with zero `sorry`. The 37 audited theorem declarations used zero custom axioms. The analytical propositions and native go/no-go checks have separate evidence. The Lean results do not establish a refinement from the Go and Solidity implementation to the transition system.

## 4. Production bridge audit and admission

### 4.1 Source audit

We audited 12 mainstream bridge implementations along four dimensions: evidence versus obligation finality, obligation identity, shared-pool rights, and behavior under silence or configuration change. For each implementation we pinned the relevant source and traced the operation that accepts the evidence, consumes a right, or changes a user's options. Table 1 summarizes the governing operation in each pinned slice. The modeled reference fixture, historical holdouts, and admission checks are reported separately.

| Bridge or protocol slice | Observation that governs the modeled release decision |
|---|---|
| Hyperbridge | Partial fills yield discrete residual obligations. A refund must leave backing for the largest admissible remaining fill. |
| IBC channel and ICS-721 | Receive and timeout refer to the original channel and packet. Application control has a separate state transition. |
| Circle CCTP V2 | A certificate can expire while a replacement under the same burn and nonce remains possible. |
| Chainlink CCIP v1.5.0 | The in-place RMN update retains prior approval. Lifting a curse can reopen the execution path. |
| Stock IBC+PFM | Callbacks authenticate their own counterparty's ACK. Revisited ledger roles can share a single physical custody balance. |
| OP Portal v1.8.0 | An admissible game-type change can allow the same withdrawal hash to be reproved. |
| LayerZero V2 | `nilify` blocks until reverification, whereas `burn` irreversibly consumes the packet in the pinned code. |
| Wormhole NTT | A rate-limit branch queues transfers. Off-chain Guardian signing is undetermined. |
| Across V3 | The spoke checks the fill deadline and consumed status. Reimbursement uses the HubPool/UMA refund root. |
| Hyperlane V3 | Delivery resolves `recipientIsm` dynamically, allowing a recipient change to alter policy for an in-flight message. |
| Arbitrum Nitro | The outbox requires a confirmed root and records the output as spent. |
| Stargate V2 | On-chain bus and path-credit guards govern queueing and spending. Off-chain Planner behavior is undetermined. |

**Table 1.** Pinned code behavior relevant to evidence, live rights, and pool access.

The fixture checker matched 13/13 expected verdicts, with zero mismatches across the 12 external slices and the matching construction from Theorem 3. The revisited PFM route illustrates why physical identity matters: a stock route can revisit $L_B$ successfully even though treating both custody roles as independent would count the same signed-root balance twice.

### 4.2 Public-history holdouts

For CCTP Standard, a non-author selected an Ethereum-to-Base pair after the extractor and candidate rule were fixed. The historical burn, mint, destination signature and Iris attestation bind 67,078,992,982 USDC base units to the same nonce and asset, conditional on the named public archives. The historical pair establishes a settlement coordinate. It leaves the current execution request underdetermined because the archive cannot show when the relevant actor obtained usable evidence or supply some receipt, finality and fee checks.

The Across holdout establishes the deployed interface and a debit of 500,545,922 USDC base units, while attributing reimbursement requires the destination fill, batch mapping and executed cash leaf. For Stargate, the named archive returned zero matching `CreditsReceived` events in the fixed 96-block finalized Ethereum window for the specified pool. The window therefore yielded no threshold-crossing pair. A path-credit exclusion would still need to account for authorized direct credit changes and eligible message dispatch. Both requests returned `needs_conditions`.

### 4.3 Read-only admission

The admission checker evaluates a typed request against service predicates. It returns `support` when the predicates are established, `reject` when a known applicable guard fails, and `needs_conditions` when required evidence is absent. Across 13 profiles, including 12 external profiles and the integrated quantity request, it returned 5 support, 6 reject, and 2 needs conditions. Wormhole NTT and Stargate V2 were the unresolved profiles, and the integrated request received support. This invocation used a different internal input from the source-audit fixture checker.

## 5. EOS-Bridge under Policy Q

### 5.1 Native authorization and consensus

Figure 1 shows how the source overlay connects two native paths. Ledgers $L_A$, $L_B$, $L_C$ and $L_D$ run the local Cosmos SDK and CometBFT stack. Ledger $L_T$ runs stock `evmd` with the settlement contracts. In one $L_A$ cache context, the added `AssignEarly` entry consumes the original packet $p$, obtains the original voucher, and submits an ICS-20 transfer to the $L_T$ vault. A successful intake ACK authorizes `Seal` and subsequent batch inclusion, after which the destination can pay against the batch. Recovery of the forwarding packet $q$ proceeds through $L_C$ and $L_B$ under the original rights. The overlay adds authority to direct the voucher into the vault while preserving its link to the holder and original asset.

![EOS-Bridge architecture and native-rights competition](figures/figure-1-architecture.svg)

**Figure 1.** Native forwarding, callback recovery, and the protected vault path. The downstream Error can be authenticated before the stock parent ACK on $L_B$ becomes available. At $L_B$, accessible backing and reserved protection cover the still-live redemptions and LP withdrawal rights. The protected path seals only after the vault intake ACK, then commits and pays at $L_T$.

From a trusted checkpoint, the EVM client at $L_T$ validates CometBFT commits and authenticates validator transitions before installing the application root for the ICS-23 membership checks. The measured validator set changes from 4 to 5 while Policy Q stays fixed. Application proofs bind the scope, root, count, total, and destination domain and vault. Each leaf also binds the original order, recipient, and amount.

At $L_A$, the early entry and standard ACK consume the same original packet commitment. At $L_T$, the fast path and a later claim share the vault's spent state for the original order. A successful transaction consumes the right and transfers the voucher atomically at its writer. In the grouping path the commitment freezes already-paid offsets and reserves the remaining funds, then subsequent payment transactions close recipient buckets as transfers succeed.

### 5.2 LP protection and proof-only withdrawal

When $L_D$ records an Error, authenticated archives can authorize an early refund while the preallocated protection covers the redeemable voucher. During ordinary recovery, $L_C$ and $L_B$ process the return path and $L_B$ moves same-asset backing from $q$ into $r$. The original LP withdrawal can then release the protection balance. The reserve bound depends on the actual movement of funds.

The proof-only entry handles final nonreceipt. It checks the LP signer, allocation, and spent status. Using its installed client for $L_A$, $L_B$ authenticates the source's committed client state for $L_D$ and verifies the original receipt key under that client. After the positive deadline, a proof of nonreceipt excludes the Error required by the early-refund entry. The LP can then withdraw before replacement without disabling ordinary timeout, replacement, or source recovery. This sequence completed in the 256- and 1,000-order runs with $q$ still in flight and replacement false at withdrawal.

### 5.3 Settlement arms

The *authenticated source root* arm (`sourceRoot`) authenticates the final source record and verifies each subsequent claim against it. *Raw direct* recomputes the batch from the original rows at $L_T$. *Groth16* checks the source consensus and membership evidence, then a succinct proof of the batch relation. The two authenticated arms enforce the same claim ownership and spent-state rules and execute the same asset transfers. When the raw transaction fails, a separately metered cached recovery can complete service from the preserved authenticated batch.

For recipient grouping, the source keeper publishes a final recipient record. Both arms authenticate that record, freeze prior fast payments, and reserve the remaining amount for the same segmented payout. Each entitlement and spent right remains bound to the original order key.

## 6. Evaluation and receipt-level accounting

### 6.1 Design and cold replay

The original runs supply the receipt and prover tables. At 64 orders, the source-root arm used an earlier source header than the corrected raw and Groth16 arms. At 256 and 1,000 orders and in the grouped workload, the arms shared an authenticated source cut, executing different original orders serially in one live world. The ranking compares the observed runs. A same-cut interpretation applies only where the arms share the source cut. The serial design does not measure contention. We measure commitment and claim or segment receipts as the target stage, and record source preparation, historical fast payments, proof generation, and recovery separately.

The later cold replay ran for about 89 minutes from persistent host launch to normal exit. It created four fresh chain worlds and four new proofs, using prepared binaries, circuit assets and local keys. A non-author checked all 13/13 bounded acceptance items, including verification of the four new proofs. At the widest workload, the target chain remained live while heavy target execution waited for proof completion, keeping the source cut and authority fixed.

### 6.2 Single-direction scaling

Table 2 shows the complete target settlement stage for the single-direction workloads. Each successful arm has one commit and $N-1$ new individual claims after a separately recorded historical fast payment. The total is the sum of commit and claim EVM receipt gas. The gas cap applies to a transaction. A stage with many successful transactions can therefore consume more gas in total than the cap.

| Orders $N$ | Target arm | Commit gas | Claim gas | Total target EVM gas |
|---:|---|---:|---:|---:|
| 64 | Authenticated source root | 254,320 | 22,638,528 | 22,892,848 |
| 64 | Raw direct, corrected height | 6,876,250 | 22,638,084 | 29,514,334 |
| 64 | Groth16 | 465,478 | 22,637,808 | 23,103,286 |
| 256 | Authenticated source root | 278,027 | 107,297,091 | 107,575,118 |
| 256 | Raw direct | 26,860,300 | 107,295,531 | 134,155,831 |
| 256 | Groth16 | 504,075 | 107,296,983 | 107,801,058 |
| 1,000 | Authenticated source root | 285,385 | 481,720,626 | 482,006,011 |
| 1,000 | Raw direct, failed | 29,999,341 | 0 | 29,999,341 |
| 1,000 | Groth16 | 496,058 | 481,730,022 | 482,226,080 |
| 1,000 | Same-batch cached recovery | 285,570 | 481,725,858 | 482,011,428 |

**Table 2.** Target-stage EVM gas in the original single-direction runs. At 64 orders, the source-root arm used an earlier authenticated header. The failed transaction occurred at the correct source height under a 30,000,000 gas cap. Its revert lacked a uniquely identified cause. The cold rerun reproduced the failure near the cap, with 29,999,209 gas. The original failed raw attempt and successful cached recovery together consumed 512,010,769 target EVM gas.

Figure 2 separates commitment from payout. At 1,000 orders, claims used 99.9408% of successful source-root target gas and 99.8971% of Groth16 target gas, each rounded to 99.9% in the abstract. At 64 orders the corresponding shares were 98.8891% and 97.9852%, and at 256 they were 99.7416% and 99.5324%. These shares use each arm's own successful target-stage EVM gas as the denominator. The source-root arm uses less target gas at every width even though both arms carry out the claims.

![Target EVM gas decomposition and prover costs](figures/figure-2-gas-and-proof.svg)

**Figure 2.** Target EVM receipts split into commitment and individual claims or grouped payout, with separate panels for commitment gas and proof generation. Each stacked panel has a scale shared by its two arms. In the widest run almost all target gas lies in individual claims. The grouped arm has a larger commitment share under its distinct payout interface. Wall time is for the proving call and excludes preparation and the resource-admission wait.

Table 3 measures the original prover runs. Its wall clock times the `fullProve` call, and RSS is the observed prover peak resident set size. At 1,000 orders, the separate resource-admission wait was 273.199 seconds and the complete proof-process interval was 438.372 seconds. Setup and compilation precede proving and are separately recorded. The reused parameters are local experimental assets.

| Workload | `fullProve` wall time (s) | Peak prover RSS (KiB) |
|---|---:|---:|
| 64 orders | 12.552 | 256,724 |
| 256 orders | 30.487 | 585,276 |
| 1,000 orders | 164.473 | 1,881,628 |
| 256 orders, 16 recipients | 44.792 | 584,872 |

**Table 3.** Proof-generation cost in the original series, with wall time rounded to milliseconds.

### 6.3 Recipient grouping

With 256 original orders and 16 recipients, each successful arm delivered the same amount through the same grouped payment interface. Eight original payments had already occurred through the fast path, and the subsequent six segments paid 248 voucher units. One commitment reserved the cash and six subsequent transactions transferred it, so each successful arm had seven receipts. Each of the 16 buckets closed after payment. The amount reconciles to 256 original unit obligations. The grouping benchmark measures one-way aggregation for a different recipient distribution.

| Arm | Commit or failed attempt | Segmented payment gas | Total target EVM gas |
|---|---:|---:|---:|
| Authenticated source summary | 4,065,019 | 1,839,822 | 5,904,841 |
| Groth16 | 4,302,511 | 1,839,822 | 6,142,333 |
| Raw direct, failed | 30,000,000 | 0 | 30,000,000 |
| Same-batch cached recovery | 4,072,524 | 1,839,822 | 5,912,346 |

**Table 4.** Original grouped target receipts for 256 orders and 16 recipients. The original raw attempt and cached recovery together consumed 35,912,346 target EVM gas.

The original grouping failure's SDK response explicitly reported out of gas, and the cold replay also recorded SDK out of gas. The widest ungrouped revert had no uniquely identified cause. The receipt review matched the SDK response to the failed EVM hash, leaving the specific inner call and maximum successful raw workload unresolved. The 237,492 gas gap between source summary and Groth16 in Table 4 is entirely in the commitment. Both arms authenticate the same final summary and pay identical measured gas for the segments. Comparing grouped and individual settlement changes the recipient distribution, fast-payment history, and payment interface together.

The later replay also gives a lower successful stage cost for the authenticated source summary at each workload. Table 5 provides separate replication values. It retains the replay's independently checked outcome and preserves the original numbers in Tables 2–4 for comparisons against the earlier stock and proof records.

| Replay workload | Authenticated source root or summary | Groth16 |
|---|---:|---:|
| 64 orders | 22,892,536 | 23,111,418 |
| 256 orders | 107,551,164 | 107,784,815 |
| 1,000 orders | 481,996,719 | 482,219,497 |
| 256 orders, 16 recipients | 5,912,639 | 6,150,155 |

**Table 5.** Successful target-stage EVM gas in the later native cold replay.

### 6.4 Lifecycle and stock callback-and-resend

The integrated lifecycle counts original payments, their verification, intermediary recovery, protection, and proof work in their own units. The per-domain ledgers classify transactions by physical domain and hash, then separate normal, recovery, and preparation roles. They report SDK gas, outer signed bytes and fees, and link $L_T$'s EVM receipts to their SDK envelopes as components. The same envelope contributes once to that domain's physical ledger. A full-ledger accounting for the largest original single-direction run identifies 31,982 physical SDK transactions and 3,018 mapped EVM components. The grouping ledger identifies 7,682 physical SDK transactions and 58 mapped EVM components. Neither these counts nor the per-domain gas ledger warrant a single cross-VM gas number. Capital for the main groups was $N$ original units per group and $3N$ across the three groups in a world. In-flight backing, protection, voucher representations, and fee currencies have separate ownership and accounting.

**Matched delivery.** The serial stock control ($N=1$) exercised ordinary recovery and recipient payment on fresh ledger state. We matched it against an unpaid order from the 64-order source-root batch. Both runs deliver one unit of the same $L_B$-issued asset to the same $L_T$ recipient, with matching voucher trace. After $L_D$ writes the application-level Error, stock PFM propagates it through $L_C$, $L_B$, and $L_A$. $L_A$ refunds the original holder, who actively signs a new transfer to the specified $L_T$ address. $L_T$ pays on receive and writes a success ACK, and $L_A$ processes it. The protected run uses `AssignEarly` and `Seal` around real vault intake, later recovers `q`, builds a source batch and pays the recipient with an $L_T$ claim. Its $L_A$ ACK confirms the vault transfer. Stock's final $L_A$ ACK concerns the recipient transfer. The ordinary destination payout is matched, while authorization, batching, and acknowledgment endpoints differ. The comparison allows stock delegation, pre-authorization and legal message bundling when the original interface supports them. The measured sender used a new signature.

Table 6 compares the physical forward and callback steps. It includes client updates when separately submitted. The two $L_D$ transactions produced byte-identical application Error ACKs even though both SDK transactions committed successfully. Their SDK gas differs by 219 and their outer sign bytes by 21. This is the most directly matched operation. The $L_A$, $L_B$, and $L_C$ measurements still include their actual packets, proof bytes, and envelope choices.

| Shared step | Protected run, transactions / SDK gas / bytes | Stock run, transactions / SDK gas / bytes |
|---|---:|---:|
| $L_A$ original send | 1 / 100,834 / 946 | 1 / 87,785 / 710 |
| $L_B$ receive and forward | 2 / 246,339 / 3,968 | 1 / 224,686 / 3,224 |
| $L_C$ receive and forward | 2 / 250,086 / 3,400 | 1 / 275,063 / 3,040 |
| $L_D$ receive and write Error | 1 / 119,500 / 2,184 | 1 / 119,719 / 2,205 |
| $L_C$ process child ACK | 2 / 196,603 / 2,675 | 1 / 148,702 / 2,169 |
| $L_B$ process `q` ACK and write parent ACK | 2 / 256,620 / 2,744 | 1 / 134,682 / 2,334 |

**Table 6.** Step-by-step accounting for the matched ordinary delivery. The protected $L_B$ callback includes the actual replacement effect.

The stock business interval includes the refund, the holder's resend, the target client update, and success ACK processing. The SDK client update at $L_T$ cost 130,148 gas and 1,962 bytes. The receive transaction delivered the asset and wrote the success ACK for 185,621 gas and 1,204 bytes. In the protected run, the corresponding target update and vault intake cost 132,113 gas and 2,136 bytes, and 708,847 gas and 10,066 bytes, respectively, for an eight-packet bundle. The selected protected claim is a separate 359,328 SDK gas and 652-byte envelope that includes its EVM receipt. The four stock closing actions on $L_A$ cost 383,888 SDK gas and 6,159 bytes. The stock holder's balance followed $1→0→1→0$ and the recipient's voucher balance $0→1$.

| Domain | Stock business transactions | Stock business SDK gas | Stock business signed bytes | Stock setup transactions | Stock setup SDK gas | Stock setup signed bytes |
|---|---:|---:|---:|---:|---:|---:|
| $L_A$ | 5 | 471,673 | 6,869 | 18 | 1,423,917 | 22,272 |
| $L_B$ | 2 | 359,368 | 5,558 | 23 | 1,769,282 | 29,179 |
| $L_C$ | 2 | 423,765 | 5,209 | 22 | 1,672,264 | 29,553 |
| $L_D$ | 1 | 119,719 | 2,205 | 9 | 665,177 | 11,116 |
| $L_T$ | 2 | 315,769 | 3,166 | 9 | 1,016,633 | 12,370 |
| All physical transactions and signed bytes | 12 | — | 23,007 | 81 | — | 104,490 |

**Table 7.** Stock IBC+PFM business and preparation resources. The disjoint classes satisfy $12+81=93$ physical SDK transactions independently checked against raw blocks.

Under the measured fee configuration, stock $L_T$ debited $2×10^{18}$ atest in business and $9×10^{18}$ atest in preparation. A local monotonic clock measured 1.7248222 seconds from the original send through $L_A$'s final success ACK. The protected trace has no comparable clock for those endpoints.

**Normal-path cost of the protection machinery.** The protected source archive and its client updates consumed 1,092,162 SDK gas and 24,741 outer signed bytes for the selected order. We assign it 14 exclusive physical transactions and a share of the joint work. The update, assignment, ACK and seal bundle at $L_A$ and update and intake bundle at $L_T$ each cover eight orders. The source root construction and destination commitment attest all 64 original obligations, including a prepaid order. Table 8 allocates the shared receipts over those denominators and counts the selected claim once.

| Domain | Protected exclusive gas / bytes | Protected with allocated shares gas / bytes | Stock measured gas / bytes |
|---|---:|---:|---:|
| $L_A$ | 1,192,996 / 25,687 | 1,653,968.0625 / 31,503.46875 | 471,673 / 6,869 |
| $L_B$ | 502,959 / 6,712 | 502,959 / 6,712 | 359,368 / 5,558 |
| $L_C$ | 446,689 / 6,075 | 446,689 / 6,075 | 423,765 / 5,209 |
| $L_D$ | 119,500 / 2,184 | 119,500 / 2,184 | 119,719 / 2,205 |
| $L_T$ | 359,328 / 652 | 468,421.75 / 2,243.4375 | 315,769 / 3,166 |

**Table 8.** SDK gas and outer signed bytes for one protected order and one matched stock payment. The protected allocated column includes its share of the batch receipts. Shared header installation, roster updates, deployment, funding and handshake setup remain separate.

*Table 8 allocation.* Add exact shares of the protected intake bundles (/8) and root operations (/64) to the exclusive receipts. The former counts the orders using each bundle, and the latter counts all original obligations attested by the root. Allocated gas is accounting over shared receipts. The comparison does not estimate marginal execution or a paid fee for the selected order.

The allocation yields about 1,182,295 additional SDK gas on $L_A$ and 152,653 additional SDK gas on $L_T$, while $L_T$ uses about 923 fewer signed bytes. The extra source work is chiefly the archive, assignment, and sealing that allow the source to act before its native callback. The integers here round the differences computed from the exact terminating values in Table 8. The protected intake bundle spent $2\times10^{18}$ atest, of which the /8 rule assigns $2.5\times10^{17}$ atest to the selected order. Stock spent $2\times10^{18}$ atest on its single order.

### 6.5 Guard checks on the replay host

During the cold replay, five on-chain calls were refused and one call failed typed validation before submission. The contract refused a settlement without an installed dynamic source root, a replayed fast payment, a claim against an already fast-paid right, an LP withdrawal before eligibility, and a genuine nonreceipt presented before the deadline. All five preserved the recorded business-state projection. The zero-deadline check used typed `Packet.ValidateBasic` without submitting a transaction. Gas, fees, nonce, and time are outside that projection.

## 7. Discussion, validity, and related work

### 7.1 What can change the measured ordering?

The choice of verifier begins with the statement that the source ledger already authenticates. A succinct consensus proof, as in zkBridge, changes the cost of authenticating the source commitment itself. If that statement fixes the final payout commitment, the destination can authenticate it and enforce the claim. If the source commits only raw leaves, or if settlement depends on flows across several independent roots, the payout mapping itself may need verification. A succinct validity proof can replace expensive recomputation for that relationship when the target's budget is tight. Evaluating that design requires pricing witness access, proof generation, and the asset transfers as well as verification. In the measured grouping interface, the source publishes the final summary and the proof receives it.

The same principle applies to an external liquidity comparator. A strategy with the same evidence, writers and execution costs can reproduce the reference policy. A source restricted to individual authenticated openings can still impose different costs on a verifier and on the prover that assembles those openings. Likewise, delegated authority or voluntarily financed inventory can move costs away from the original sender. A full-service comparison would have to show whether it preserves the same refund and one-shot rights, protection shares, withdrawal opportunities, and physical redemption menu. The stock control establishes ordinary payout equivalence for its matched delivery.

### 7.2 What cryptography can establish

A proof can establish that an action is eligible, while the ledger must still perform and record the authorized transition. If a ledger never consults current state when validating a previously issued credential, a proof elsewhere cannot consume that credential there. Nor can a proof fund a redemption that becomes available before replacement. These constraints separate state-gated release into distinct designs: an online holder who verifies a proof and releases a secret, a public proof used as an adaptor witness, and release of an independent secret or usable signature after the payer has gone offline. A later-public witness need not reveal an independent secret, and witness encryption for false statements does not by itself cover an already satisfiable statement whose witness is unknown. [Witness encryption](#ref-we)

The unresolved scriptless interface asks whether an offline payer can prepare a fixed native destination transaction that a holder of later authentic CometBFT commits, roster updates, and state evidence can complete with an ordinary signature. Source validators would emit their usual consensus messages, and the destination would retain its ordinary validator, without an additional event signer or secret-share service. The available evidence gives neither a full construction nor an impossibility proof. Existing adaptor channels support witness-driven signature adaptation, secret retrieval can involve miners, and oracle-based payments can release a native signature following an event attestation. McFly uses a prearranged signature release interface, and generic adaptors for NP relations provide a different signature capability. The reference system studied here has a contract-capable target and uses state verification with an authorized vault. [Adaptor channels](#ref-channels) · [Blockchain secrets](#ref-secrets) · [Oracle-based payments](#ref-oracle) · [McFly](#ref-mcfly) · [Generic adaptors](#ref-np)

### 7.3 Threats to Validity and Falsification

The bounds depend on the decision cuts, conservation premises, and legal continuations in the model. A newly authenticated fact that separates an observation pair removes that witness at the enriched cut. A funded continuation that meets the same immediate LP withdrawal and redemption rights with a smaller reserve would refute the saturated-prefix argument. A successful schedule using fewer complete calls under the unchanged uncached interface would refute its native mapping or the stated schedule result. The source audit characterizes pinned behavior. Its public holdouts condition on particular archive responses and cannot establish the prevalence of the mechanisms. A matching Stargate event in the fixed window would overturn the reported archive count, while an executed Across refund leaf linked to the held-out deposit would change that holdout's status.

The evaluation uses local serial transactions and prepared toolchain and proving assets. Its cold replay measures fresh chain state under those prerequisites, and verification by a non-author on the project is an internal artifact check. The formal results apply to the stated models, and the native refusals observe particular calls and business-state projections. These sources provide no production throughput, latency, general security assessment, or Go and Solidity refinement theorem.

Receipt accounting is directly falsifiable by an unpaired SDK envelope, a misattributed signed fee, or a recipient balance change inconsistent with its order. The original 64-order source-root arm uses a different authenticated cut from the corrected comparators. A separate cold run reproduces the ordering on its own cuts. The stock control and protected run share the original asset, amount, and recipient, but their authority, final acknowledgment, and batch denominators differ. Consequently, the allocated overhead measures the observed implementation under the stated rule, and the full LP-service cost and a matched end-to-end timing comparison remain open.

### 7.4 Related Work

**Communication and settlement.** Zamyatin et al. reduce cross-ledger communication to fair exchange and distinguish the role of the common trust abstraction. Herlihy studies graph-structured swaps using timelocks. Herlihy, Liskov, and Shrira distinguish synchrony assumptions for cross-chain deals, using a common ledger in the semi-synchronous construction. XCLAIM separates backing, issuance, and redemption with collateralized vaults and economic compensation. Our model starts with an authenticated communication path and asks when a native refund becomes exercisable, which claims then compete for an original asset, and when the LP's original withdrawal can be honored. [SoK](#ref-sok) · [Atomic swaps](#ref-swaps) · [Cross-chain deals](#ref-deals) · [XCLAIM](#ref-xclaim)

**Shared coordination and packet semantics.** Blitz makes revocation visible across payment channels through a shared ledger event. AC3WN records a commit-or-refund decision in a nonforking witness network, and ATG compiles conditional-transfer graphs into protocols with formal correctness properties. These are distinct choices in our modeled budget, and classic escrow transactional methods supply the underlying conservation principle. IBC gives packet identity, authenticated delivery, ACK, and timeout rules. PFM builds its forwarding and refund behavior on those interfaces by binding child completion to the parent callback. The fixed ACK schedule concerns an additional local constraint: an unchanged writer performs its own uncached verification. A reusable ticket or authenticated multiproof changes that constraint. [Blitz](#ref-blitz) · [AC3WN](#ref-ac3wn) · [ATG](#ref-atg) · [Escrow transactional method](#ref-escrow) · [IBC](#ref-ibc) · [Packet Forward Middleware](#ref-pfm)

**Bridge security and measurement.** Zhang et al. classify bridge verification designs and use attack cases to organize the security consequences. Hu et al. reconstruct and analyze cross-chain transactions using bridge-specific semantics. We inspect the evidence required at settlement and withdrawal cuts, then distinguish an originated order from an end-to-end payment or attributed reimbursement when only a subset of the historical record is available. Senpinar, Kraner, and Tessone compare cost and latency for intent and non-intent bridges in controlled mainnet transfers. Our receipt comparison uses a matched original-right cash delivery and exposes separate setup, payment, and recovery effects. [Attack taxonomy](#ref-raid) · [Cross-chain transaction analysis](#ref-hu) · [Intent and non-intent benchmarking](#ref-intent-benchmark)

**Liquidity and succinct verification.** Across separates an intent, a relayer-funded fill, and an optimistically verified reimbursement through UMA. Its destination liquidity and dispute assumptions explain why transfer speed and settlement cost remain distinct measurements. zkBridge, in turn, uses succinct proofs to verify source consensus at the destination, including for a Cosmos-to-Ethereum implementation. The Groth16 arm here checks a batch relation after the source consensus and membership proofs have been checked. Its cost ordering therefore addresses an authenticated-summary setting and leaves the economics of succinct consensus verification to a different comparison. [Across](#ref-across) · [zkBridge](#ref-zkbridge)

## 8. Conclusion

A cross-chain settlement service inherits the evidentiary needs, capital claims, and state changes of the rights it preserves. The fixed quantity implementation shows that an early-exit service has measurable normal-path overhead, and that batch proofs can leave almost all target gas in individual payments when the source already authenticates the payout commitment. Making the rights and receipts explicit gives designers a basis for deciding which verification, capital, and payment work a proposed optimization can remove.

## References

<a id="ref-sok"></a>
Alexei Zamyatin, Mustafa Al-Bassam, Dionysis Zindros, Eleftherios Kokoris-Kogias, Pedro Moreno-Sanchez, Aggelos Kiayias, and William J. Knottenbelt. *SoK: Communication Across Distributed Ledgers*. Financial Cryptography and Data Security (FC), 2021. [Publication](https://doi.org/10.1007/978-3-662-64331-0_1)

<a id="ref-swaps"></a>
Maurice Herlihy. *Atomic Cross-Chain Swaps*. ACM Symposium on Principles of Distributed Computing (PODC), 2018. [Publication](https://doi.org/10.1145/3212734.3212736)

<a id="ref-deals"></a>
Maurice Herlihy, Barbara Liskov, and Liuba Shrira. *Cross-Chain Deals and Adversarial Commerce*. Proceedings of the VLDB Endowment, 2019. [Publication](https://doi.org/10.14778/3364324.3364326)

<a id="ref-xclaim"></a>
Alexei Zamyatin, Dominik Harz, Joshua Lind, Panayiotis Panayiotou, Arthur Gervais, and William Knottenbelt. *XCLAIM: Trustless, Interoperable, Cryptocurrency-Backed Assets*. IEEE Symposium on Security and Privacy, 2019. [Publication](https://doi.org/10.1109/SP.2019.00085)

<a id="ref-blitz"></a>
Lukas Aumayr, Pedro Moreno-Sanchez, Aniket Kate, and Matteo Maffei. *Blitz: Secure Multi-Hop Payments Without Two-Phase Commits*. USENIX Security Symposium, 2021. [Publication](https://www.usenix.org/conference/usenixsecurity21/presentation/aumayr)

<a id="ref-ac3wn"></a>
Victor Zakhary, Divyakant Agrawal, and Amr El Abbadi. *Atomic Commitment Across Blockchains*. Proceedings of the VLDB Endowment, 2020. [Publication](https://doi.org/10.14778/3397230.3397231)

<a id="ref-atg"></a>
Stephan Dübler, Federico Badaloni, Pedro Moreno-Sanchez, and Clara Schneidewind. *Atomic Transfer Graphs: Secure-by-Design Protocols for Heterogeneous Blockchain Ecosystems*. IEEE Computer Security Foundations Symposium (CSF), 2025. [Conference program](https://csf2025.ieee-security.org/program.html)

<a id="ref-zkbridge"></a>
Tiancheng Xie, Jiaheng Zhang, Zerui Cheng, Fan Zhang, Yupeng Zhang, Yongzheng Jia, Dan Boneh, and Dawn Song. *zkBridge: Trustless Cross-chain Bridges Made Practical*. ACM Conference on Computer and Communications Security (CCS), 2022. [Publication](https://doi.org/10.1145/3548606.3560652)

<a id="ref-escrow"></a>
Patrick E. O'Neil. *The Escrow Transactional Method*. ACM Transactions on Database Systems, 1986. [Published paper](https://ics.uci.edu/~cs223/papers/p405-o_neil.pdf)

<a id="ref-we"></a>
Sanjam Garg, Craig Gentry, Amit Sahai, and Brent Waters. *Witness Encryption and its Applications*. ACM Symposium on Theory of Computing (STOC), 2013. [Publication](https://doi.org/10.1145/2488608.2488667)

<a id="ref-channels"></a>
Lukas Aumayr, Oguzhan Ersoy, Andreas Erwig, Sebastian Faust, Kristina Hostáková, Matteo Maffei, Pedro Moreno-Sanchez, and Siavash Riahi. *Generalized Channels from Limited Blockchain Scripts and Adaptor Signatures*. ASIACRYPT, 2021. [Publication](https://doi.org/10.1007/978-3-030-92075-3_22)

<a id="ref-secrets"></a>
Vipul Goyal, Abhiram Kothapalli, Elisaweta Masserova, Bryan Parno, and Yifan Song. *Storing and Retrieving Secrets on a Blockchain*. Public-Key Cryptography (PKC), 2022. [Publication](https://doi.org/10.1007/978-3-030-97121-2_10)

<a id="ref-oracle"></a>
Varun Madathil, Sri Aravinda Krishnan Thyagarajan, Dimitrios Vasilopoulos, Lloyd Fournier, Giulio Malavolta, and Pedro Moreno-Sanchez. *Cryptographic Oracle-Based Conditional Payments*. Network and Distributed System Security Symposium (NDSS), 2023. [Publication](https://www.ndss-symposium.org/ndss-paper/cryptographic-oracle-based-conditional-payments/)

<a id="ref-mcfly"></a>
Nico Döttling, Lucjan Hanzlik, Bernardo Magri, and Stella Wohnig. *McFly: Verifiable Encryption to the Future Made Practical*. Financial Cryptography and Data Security (FC), 2023. [Publication](https://doi.org/10.1007/978-3-031-47754-6_15)

<a id="ref-np"></a>
Xiangyu Liu, Ioannis Tzannetos, and Vassilis Zikas. *Adaptor Signatures: New Security Definition and a Generic Construction for NP Relations*. ASIACRYPT, 2024. [Publication](https://doi.org/10.1007/978-981-96-0888-1_6)

<a id="ref-ibc"></a>
Christopher Goes. *The Interblockchain Communication Protocol: An Overview*. arXiv, 2020. [Preprint](https://arxiv.org/abs/2006.15918) · [Channel and packet specification](https://github.com/lfdt-ibc/ibc/blob/main/spec/core/ics-004-channel-and-packet-semantics/README.md)

<a id="ref-pfm"></a>
Cosmos IBC Apps contributors. *Packet Forward Middleware*. Software documentation, v8.2.0, 2025. [Pinned documentation](https://github.com/cosmos/ibc-apps/blob/e16c798c788097d457144530642b9b3455ab6a4b/middleware/packet-forward-middleware/README.md)

<a id="ref-raid"></a>
Mengya Zhang, Xiaokuan Zhang, Yinqian Zhang, and Zhiqiang Lin. *Cross-Chain Bridges: Attack Taxonomy, Defenses, and Open Problems*. ACM International Symposium on Research in Attacks, Intrusions and Defenses (RAID), 2024. [Publication](https://doi.org/10.1145/3678890.3678894)

<a id="ref-hu"></a>
Xiaohui Hu, Hang Feng, Pengcheng Xia, Gareth Tyson, Lei Wu, Yajin Zhou, and Haoyu Wang. *Piecing Together the Jigsaw Puzzle of Transactions on Heterogeneous Blockchain Networks*. Proceedings of the ACM on Measurement and Analysis of Computing Systems, 2024. [Publication](https://doi.org/10.1145/3700424)

<a id="ref-intent-benchmark"></a>
Gian Seyitcan Senpinar, Benjamin Kraner, and Claudio J. Tessone. *Cost and Latency Benchmarking of Intent- and Non-Intent-Based Cross-Chain Bridges*. IEEE International Conference on Blockchain and Cryptocurrency (ICBC), 2026. [Publication](https://doi.org/10.1109/ICBC67748.2026.11575469)

<a id="ref-across"></a>
Across Protocol. *How Across prioritizes security: modularity and the interoperable future*. Protocol research note, 2024. [Protocol note](https://across.to/blog/How-Across-prioritizes-security-modularity-and-the-interoperable-future)
