"""Create the integrated Go overlay without changing a frozen native source."""
import argparse,json,subprocess
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
NATIVE=ROOT/'EXP/l3-native-settlement-interface'
def once(text,old,new):
    if text.count(old)!=1:raise ValueError('overlay anchor changed: '+old[:100])
    return text.replace(old,new,1)
def main():
    p=argparse.ArgumentParser();p.add_argument('output');a=p.parse_args()
    out=Path(a.output).resolve();out.mkdir(parents=True,exist_ok=True)
    for tool in ('consensuswriteroverlay','destinationauthorityoverlay'):
        subprocess.run(['go','run','./tools/'+tool,'-out',str(out)],cwd=NATIVE,check=True)
    mapping=json.loads((out/'destination-authority-overlay.json').read_text())['Replace']
    handshake=(NATIVE/'handshake_test.go').read_text(encoding='utf-8')
    handshake=once(handshake,'e.Chain.ConstructUpdateTMClientHeader(e.Counterparty.Chain, e.ClientID)','integratedUpdateTMClientHeader(n,e)')
    (out/'integrated-handshake_test.go').write_text(handshake,encoding='utf-8')
    mapping[str(NATIVE/'handshake_test.go')]=str(out/'integrated-handshake_test.go')
    history=out/'historical-header_test.go'
    history.write_text((HERE/'historical-header_test.go.txt').read_text(encoding='utf-8'),encoding='utf-8')
    mapping[str(NATIVE/'integrated_historical_header_test.go')]=str(history)
    driver=(out/'secp-consensus-driver_test.go').read_text(encoding='utf-8')
    driver=driver.replace('id == "B-0"','(id == "A-0" || id == "B-0")')
    driver=driver.replace('voteTime = block.Time.Add(time.Second)','voteTime = block.Time.Add(time.Millisecond)')
    driver=driver.replace('sdk.NewCoins(), 4_000_000,','sdk.NewCoins(), 100_000_000,')
    (out/'dynamic-driver_test.go').write_text(driver,encoding='utf-8')
    mapping[str(NATIVE/'comet_driver_test.go')]=str(out/'dynamic-driver_test.go')
    network=(NATIVE/'network_test.go').read_text(encoding='utf-8')
    first='n.a = n.start(route.AChain, []genesisWallet{wallet(n.orders[0].holder, 0), wallet(n.orders[1].holder, 0), wallet(n.other, 0)}, &route, extras...)'
    second='n.b = n.start(route.BChain, []genesisWallet{wallet(n.origin, n.orders[0].amount+n.orders[1].amount+backing), wallet(n.orders[0].provider, n.orders[0].amount), wallet(n.orders[1].provider, n.orders[1].amount)}, nil, extras...)'
    network=once(network,first,'walletsA,walletsB := integratedGenesisWallets(n)\n n.a = n.start(route.AChain,walletsA,&route,extras...)')
    network=once(network,second,'n.b = n.start(route.BChain,walletsB,nil,extras...)')
    (out/'integrated-network_test.go').write_text(network,encoding='utf-8')
    mapping[str(NATIVE/'network_test.go')]=str(out/'integrated-network_test.go')
    evidence=(NATIVE/'consensus_writer_source_test.go').read_text(encoding='utf-8')
    evidence=once(evidence,'require.Len(t, votes, 4)','require.Len(t, votes, len(block.Validators.Validators))')
    (out/'dynamic-evidence_test.go').write_text(evidence,encoding='utf-8')
    mapping[str(NATIVE/'consensus_writer_source_test.go')]=str(out/'dynamic-evidence_test.go')
    profiles=[Path(v) for v in mapping.values() if v.endswith('destination-protection.go')]
    if len(profiles)!=1:raise ValueError('missing destination profile')
    profile=profiles[0];text=profile.read_text(encoding='utf-8')
    text=text.replace('EOS/IndependentNativeProtection/v1','EOS/OriginalVoucherSettlement/v1')
    text=text.replace('evm/native-wei','ibc/1D31AE00C2C6994C7BBA5E402F0DFEEBF77777A46D91E812C83B3C0180679C60')
    profile.write_text(text,encoding='utf-8')
    for name in ('keeper.go','assign.go','custody.pb.go'):
        mapping[str(NATIVE/'custody'/name)]=str(HERE/'generated'/name)
    for virtual,actual in [('custody/batch_integrated.go','generated/batch.go'),('custody/poseidon_integrated.go','generated/poseidon.go')]:
        mapping[str(NATIVE/virtual)]=str(HERE/actual)
    snapshot=out/'integrated-system-source_test.go'
    snapshot.write_text((HERE/'native_test.go').read_text(encoding='utf-8'),encoding='utf-8')
    mapping[str(NATIVE/'integrated_system_test.go')]=str(snapshot)
    (out/'integrated-overlay.json').write_text(json.dumps({'Replace':mapping},indent=2),encoding='utf-8')
    print(out/'integrated-overlay.json')
if __name__=='__main__':main()
