"""Exact120 plus six restored suppliers; all original gate qualifications retained."""
import json
from baseline120_authority import normal,verify_baseline120
EXTRA=(
 'P196.Agent107FoldedTransducer.Agent107TransducerDefs',
 'P196.Actual196FourteenSourceEighteenOneGrowing',
 'P196.Actual196FourteenSourceEighteenTerminalReturn',
 'P196.Actual196TwoFourteenOuterBoundaryDescent',
 'P196.Actual196TwoFourteenOuterOneZeroCorrelation',
 'P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext')
def verify_portable_authority(C,P,P120,PORT,OLD,W,R,L,K,exact,need,sha,pin):
    verify_baseline120(C,P120,OLD,W,R,L,K,exact,need,sha,pin)
    a=C['portable_recovery_authority']
    need(a['schema']=='p196.1616.portable126-authority.v1','exact126 authority schema differs')
    need(set(P['providers'])-set(P120['providers'])==set(EXTRA) and len(P['providers'])==126,'six selected additions differ')
    need(all(P['providers'][n]==p for n,p in P120['providers'].items()),'baseline120 original tuples differ')
    need(P['providers'][EXTRA[0]]==OLD['providers'][EXTRA[0]],'Agent107 original84 tuple differs')
    for key in ('scope_copy','priority9_result','extra_recovery_index','portable136','decoder_repair_history'):
        e=a[key];exact((W/e['relative_path']).read_bytes(),e)
    recovery=json.loads((W/a['priority9_result']['relative_path']).read_bytes())
    need(recovery['schema']=='p196.priority9.restore-report.v1' and recovery['status']=='RESTORED_PRIORITY9_EXACT_BYTES','actual priority9 restoration missing')
    need((recovery['verified_existing120'],recovery['restored_provider_count'],recovery['resulting_provider_count'],recovery['physical_inputs_verified'])==(120,9,129,52),'actual restoration count differs')
    need(normal(recovery['index'])==normal(a['extra_recovery_index']),'original decoder input identity differs')
    need(all(recovery[k]==0 for k in ('new_compilations','new_replays','new_admissions','new_target_native_actions')),'restoration invoked proof work')
    need(recovery['historical_fourth_gate_imputed'] is False and recovery['canonical_adoption_imputed'] is False,'restoration upgraded old qualification')
    restored={x['module']:x for x in recovery['records']}
    need(len(restored)==len(recovery['records'])==9 and set(EXTRA)<=set(restored),'six required original restoration rows missing')
    need(PORT['provider_count']==len(PORT['providers'])==136 and all(PORT[k]==0 for k in ('new_compilations','new_replays','new_admissions')),'portable locations include proof work')
    copy=json.loads((W/a['scope_copy']['relative_path']).read_bytes())
    need(copy['status']=='EXACT_ACCEPTED_BYTES_NO_NATIVE' and copy['provider_count']==126 and copy['accepted_replays']==copy['accepted_rebuilds']==0,'owned scope copy differs')
    rows={x['module']:x for x in copy['records']}
    need(len(rows)==len(copy['records'])==126 and set(rows)==set(P['providers']),'owned source/object copies incomplete')
    for n,p in P['providers'].items():
        need(PORT['providers'][n]['imports']==rows[n]['imports']==p['imports'],'portable import tuple differs')
        for kind in ('source','object'):
            need(normal(rows[n]['local'][kind]['selected'])==normal(PORT['providers'][n][kind])==normal(p[kind]),'copied or located provider tuple differs')
            if n in EXTRA:
                need(normal(restored[n][kind])==normal(p[kind]),'actual priority9 restored tuple differs')
        if n in EXTRA:need(restored[n]['imports']==p['imports'],'restored extra imports differ')
    need(set(a['additional_historical_gates'])==set(EXTRA[1:]),'exact five historical supplier gates differ')
    for n in EXTRA[1:]:
        p=P['providers'][n];e=p['evidence'];gate=a['additional_historical_gates'][n]
        need(normal(gate)==normal(e['gate']),'original historical gate identity differs')
        exact((W/gate['relative_path']).read_bytes(),gate)
        acts=[x.get('original_action',x) for x in e['actions']]
        need(len(acts)==3 and all(x['exit_code']==0 and not x['wall_timeout'] for x in acts),'original historical three passes differ')
        need(all(x['limits']['wall_seconds']==1210 and x['limits']['cpu_seconds']==1200 and x['limits']['address_space_bytes']==8589934592 and x['limits']['threads']==1 for x in acts),'original historical limits differ')
        need(normal(e['original_state']['source'])==normal(p['source']) and normal(e['original_state']['object'])==normal(p['object']),'original historical state tuple differs')
        need(e['same_object'] is True and e['original_gate_count']==3 and e['fourth_gate_imputed'] is False and e['canonical_adoption_imputed'] is False,'historical qualification upgraded')
    need(C['retained_acceptances']=={},'unselected scoped supplier introduced')
    need(a['accepted_proof_rebuilds']==a['accepted_proof_replays']==0 and a['historical_fourth_gate_imputed'] is False and a['canonical_adoption_imputed'] is False,'no-replay historical boundary differs')
