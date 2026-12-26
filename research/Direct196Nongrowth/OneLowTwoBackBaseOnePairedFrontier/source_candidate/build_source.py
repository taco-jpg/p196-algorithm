from pathlib import Path
import json,re,importlib.util
P=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('audit_utils',P/'audit_utils.py');U=importlib.util.module_from_spec(spec);spec.loader.exec_module(U)
MODULE='P196.Direct196Nongrowth.OneLowTwoBackBaseOnePairedFrontier'
SOURCE=MODULE.split('.')[-1]+'.lean.txt'
def read(n):return(P/n).read_text()
def write(n,s):(P/n).write_text(s)
def save(n,x):write(n,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def declaration(s,n):
 m=re.search(r'(?m)^(?:private )?theorem '+re.escape(n)+r'\b',s);assert m,n
 tail=s[m.start():];end=re.search(r'\n(?=(?:private theorem|theorem|def|end|#print)\b)',tail)
 return tail[:end.start()+1] if end else tail
def main():
 frontier=read('context/Frontier.lean.txt');corridor=read('context/OddSevenCorridor.lean.txt');prefix=read('context/CompiledPrefixParent.lean.txt');base=read('context/BaseOneStop.lean.txt')
 imports=['P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopFrontier','P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedPrefixExit']
 opens=re.findall(r'(?m)^open .+$',frontier)+['open '+x for x in imports]
 header='\n'.join('import '+x for x in imports)+'\n\n/- The complete25-domain parent is retained. The paired-return branch uses\n   its existing initial-digit guards and the same selected prefix. -/\nnamespace '+MODULE+'\n'+'\n'.join(opens)+'\n'+'\n'.join(re.findall(r'(?m)^set_option .+$',frontier))+'\n\n';write('Header.lean.inc',header)
 names=['strict_of_le_ne','nine_before_selected','successor_distance_decreases','returned_stop_distance','after_two_cursor','small_four_nine_ports','incoming_excludes_two','four_incoming_matched','inlet_supplies_frame','seven_reentry_fields']
 helpers=[(n,'context/OddSevenCorridor.lean.txt',corridor) for n in names]+[(n,'context/CompiledPrefixParent.lean.txt',prefix) for n in ['ng_emission','prefix_one_seven_t_carry_two']]+[('stop_rank_below_origin','context/BaseOneStop.lean.txt',base)]
 copied=''.join(declaration(s,n) for n,_,s in helpers);write('CopiedHelpers.lean.inc',copied)
 save('COPIED_HELPERS.json',{n:{'origin':origin,'declaration':declaration(s,n),'pin':U.pin(declaration(s,n))} for n,origin,s in helpers})
 oldbridge=U.theorem(corridor,'physical_seven_four_paired_bridge');bridgeargs,_=U.split_type(oldbridge)
 bridgeargs=bridgeargs.replace('(hSelectedE : selected<E)','(hSelectedL : selected<L)')+'''\n    (hFirst : u 0=1)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hStrict : k+1<selected) (hFour : u (k+1)=4)'''
 bridge_result='''OddSevenFourBridge e u E L k selected ∧
    FourReturnCorridor e u E L (k+1) selected ∧
    ∃ pairedN,
      MirroredSelectedPrefix u L (k+3) selected ∧
      MirroredPairedStop e u E L (k+2) selected pairedN ∧
      BelowAncestorPairedStop e u E L (k+2) selected pairedN ∧
      selected-(k+2+2*pairedN+1)<selected-(k+1)'''
 bridge='private theorem paired_four_return_from_prefix'+bridgeargs+' :\n    '+bridge_result+' := by\n'+read('PairedBridgeProof.lean.inc');write('PrivateBridge.lean.inc',bridge)
 tail=declaration(corridor,'selected_odd_seven_four_corridor').split('  intro hFirstSeven hSecondSeven\n',1)[1].split('  exact physical_seven_four_paired_bridge',1)[0]
 tail=re.sub(r'\bi\b','currentStop',tail).replace('hParent.2.1 hFirstSeven','hAdvanced.2.1 hFirstSeven')
 write('CopiedReentryTail.lean.inc',tail)
 publicproof='''  have hParent := selected_base_one_stop_frontier e u E L origin currentStop selected
    he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0
    hOrigin hLe hSelectedRoom hFrame hCases hEqual hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hFirst hSecond hFour hFirstSeven hSecondSeven hLaterStrict hLaterFour
  have hAdvanced : BaseOneAdvancedComplete e u E L currentStop selected :=
    (hParent.2 hFirst hFour).1
  have hLTwo : 2≤L := width_at_least_two E L currentStop hEL hCurrent0 hCurrentE
  have hTTwo : carry (nextColumns u L) 2=1 :=
    prefix_one_seven_t_carry_two u L hu hLTwo hU0 hFirst hSecond
'''+tail+'''  obtain ⟨hBridge,hReturn,pairedN,hSamePrefix,hStrongStop,hStop,_hSupplierRank⟩ :=
    paired_four_return_from_prefix e u E L k selected
      he hu hEL heg heu hU0 hT0 hR0 hEThree hLowAt
      hNextUL hNextUB hNextTL hNextTB hNextRL hNextRB
      hKStrict hSelectedRoom hTailPrefix hExitAt hFirst hTTwo hLaterStrict hLaterFour
  have hBridgeAt : OddSevenFourBridge e u E L (currentStop+2) selected := hBridge
  have hReturnAt : FourReturnCorridor e u E L (currentStop+3) selected := hReturn
  have hPrefixAt : MirroredSelectedPrefix u L (currentStop+5) selected := hSamePrefix
  have hStrongAt : MirroredPairedStop e u E L (currentStop+4) selected pairedN := hStrongStop
  have hStopAt : BelowAncestorPairedStop e u E L (currentStop+4) selected pairedN := hStop
  have hStopLe : currentStop+4+2*pairedN+1≤selected := hStopAt.2.1
  obtain ⟨hCurrentRank,hOriginRank⟩ :=
    stop_rank_below_origin origin currentStop selected pairedN hOrigin hStopLe
  refine ⟨⟨hBridgeAt,hReturnAt,pairedN,hStopAt,hCurrentRank,hOriginRank⟩,
    pairedN,hPrefixAt,hStrongAt,hStopAt,hCurrentRank,hOriginRank,?_⟩
  intro hEndpoint
  rw [hEndpoint]
  exact hStopAt.2.2.1
'''
 write('PublicProof.lean.inc',publicproof)
 parenttype=U.theorem(frontier,'selected_base_one_stop_frontier');args,_=U.split_type(parenttype)
 public='theorem selected_base_one_paired_frontier'+args+' :\n    BaseOnePairedFrontier e u E L origin currentStop selected := by\n'+publicproof+'\n';write('PublicPoint.lean.inc',public)
 fragments=['Header.lean.inc','Definitions.lean.inc','CopiedHelpers.lean.inc','Geometry.lean.inc','PrivateBridge.lean.inc','PublicPoint.lean.inc']
 source=''.join(read(x) for x in fragments)+'end '+MODULE+'\n';write(SOURCE,source)
 fc=json.loads(read('context/FrontierConstruction.json'));pc=json.loads(read('context/PairedPrefixConstruction.json'))
 external={**fc['external_definitions'],**fc['own_definitions'],**pc['external_definitions'],**pc['own_definitions']};own=U.definitions(read('Definitions.lean.inc'));auditdefs,renamings=U.alpha_defs({**external,**own})
 name='selected_base_one_paired_frontier';typ=U.theorem(source,name);args,result=U.split_type(typ);argnames=U.binders(args);ea,ua=U.expand(args,auditdefs);er,ur=U.expand(result,auditdefs);expanded=ea+' :\n    '+er
 example='example'+expanded+' := by\n  exact '+MODULE+'.'+name+' '+' '.join(argnames)+'\n';audit='import '+MODULE+'\n\n'+'\n'.join(opens)+'\nopen '+MODULE+'\nset_option autoImplicit false\n\n'+example+'\n#print axioms '+MODULE+'.'+name+'\n';write('ImportedAudit.lean.txt',audit)
 ep={'name':name,'fully_qualified_name':MODULE+'.'+name,'argument_count':len(argnames),'argument_names':argnames,'source_type':typ,'expanded_type':expanded,'unfolded_definitions':list(dict.fromkeys(ua+ur)),'complete_audit_example':example}
 save('ENDPOINTS.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'imports':imports,'full_endpoint_count':1,'endpoints':[ep],'status':'SOURCE_ONLY_NATIVE_PENDING'})
 save('CONSTRUCTION.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'source_fragments':fragments,'parent_type':parenttype,'external_definitions':external,'own_definitions':own,'audit_definitions':auditdefs,'audit_local_binder_renamings':renamings,'bridge_original_type':oldbridge,'bridge_private_type':bridgeargs+' :\n    '+bridge_result,'reentry_original_declaration':declaration(corridor,'selected_odd_seven_four_corridor'),'reentry_original_slice':declaration(corridor,'selected_odd_seven_four_corridor').split('  intro hFirstSeven hSecondSeven\n',1)[1].split('  exact physical_seven_four_paired_bridge',1)[0],'reentry_renamings':{'i':'currentStop','hParent.2.1 hFirstSeven':'hAdvanced.2.1 hFirstSeven'},'new_selected_prefix_export':'88baefb04a7df65b19bb73b0446ac1610184cc3f'})
 save('CONTEXT_MANIFEST.json',{str(f.relative_to(P/'context')):U.pin(f.read_text()) for f in sorted((P/'context').rglob('*')) if f.is_file()})
 save('PROVENANCE.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'whole_parent_packet':'8237758a7666accce5770ba2868871bb210f195f','prefix_export_packet':'88baefb04a7df65b19bb73b0446ac1610184cc3f','prefix_helper_origin_packet':'db06cfe8322911500b65bca18177adb6bc165201','prefix_helper_status':'Exact copied helper source compiled and same-object replayed; the complete parent audit timed out. No parent admission is claimed.','new_domain_hypotheses':0,'public_domain':'Exact25 argument bytes from the whole previous parent. u0=1 and u1=7 are conclusion-side guards.','preserved_selected':'Same selected/currentStop/origin and all previous histories. One new finite supplier invocation chooses a single pairedN reused in every new record.','actions':{'native':0,'provider_original':0,'ref_main':0,'new_scalar_table':0,'acceptance_claim':False}})
 write('PROOF.md','# Same-stop paired return through the ancestor endpoint\n\nThe complete25-argument frontier is retained. The new controlled branch has the existing u0=1 and u1=7 guards, two U7 guards and the following strict-U4 guard. It has no selected<E assumption.\n\nThe prefix helper and its emission helper are literal db06 source bytes; their parent compiled and replayed, while its full audit timed out. The leading digits give the actual T carry at2. The exact U7 reentry projections are copied from the earlier corridor proof. At its strict U4 point, the accepted FourSmall point supplies the next U-back1. The previous public endpoint-room lemma excludes that next point being E using u0=1. This supplies the physical FourSmall incoming and FourNine APIs without a new room premise.\n\nThe new prefix-only export is necessary because the25-argument caller does not have the stronger selected Q/S/Z certificate. The copied accepted finite proof preserves the same selected index, every earlier pair, every earlier point, both stop-position alternatives and stop+1<E. The same pairedN is used for the older BelowAncestorPairedStop view, both distance decreases and the new stronger result. The selected=E case makes this returned stop strict by its proven room.\n\nEvery older parent alternative and guard remains, including all unrelated equality exits. No additional U9 guard, A-base descent, scalar table or orbit occurrence is introduced. New module and its prefix export remain source-only pending independent/native verification.\n')
 print(json.dumps({'source':U.pin(source),'audit':U.pin(audit),'arguments':len(argnames)}))
if __name__=='__main__':main()
