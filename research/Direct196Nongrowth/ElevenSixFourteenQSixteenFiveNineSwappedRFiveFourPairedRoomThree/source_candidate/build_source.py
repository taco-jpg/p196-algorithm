from pathlib import Path
import json,re,importlib.util
P=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('audit_utils',P/'audit_utils.py');U=importlib.util.module_from_spec(spec);spec.loader.exec_module(U)
PARENT='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedTerminal'
MODULE='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedRoomThree'
GENERIC='P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedStopThreeRoom'
OLDNAME='actual196_q_sixteen_five_nine_swapped_r_five_four_paired_terminal'
NAME='actual196_q_sixteen_five_nine_swapped_r_five_four_paired_room_three'
SOURCE=MODULE.split('.')[-1]+'.lean.txt'
def read(n):return(P/n).read_text()
def write(n,s):(P/n).write_text(s)
def save(n,x):write(n,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def main():
 parent=read('context/Parent.lean.txt');pa=read('context/ParentAudit.lean.txt');pm=json.loads(read('context/ParentEndpoints.json'));pd=json.loads(read('context/ParentDelta.json'));sd=json.loads(read('context/PairedStopExpansion.json'))
 assert U.pin(parent)==pm['source'];assert U.pin(pa)==pm['audit']
 pos=parent.index('theorem '+OLDNAME);proofpos=parent.index(' := by\n',pos);oldhead=parent[pos:proofpos]
 oldtail='∃ pairCount, MirroredPairedStop (columnSum e E) u E L k selected pairCount ∧ PairedTerminalProfile u L (k+2*pairCount+1) selected'
 newtail=oldtail+' ∧ (k+2*pairCount+1)+2<E';assert oldhead.count(oldtail)==1
 head=oldhead.replace('theorem '+OLDNAME,'theorem '+NAME,1).replace(oldtail,newtail)
 assert head.replace(newtail,oldtail).replace('theorem '+NAME,'theorem '+OLDNAME,1)==oldhead
 write('PublicHeader.lean.inc',head)
 originalproof=parent[proofpos:parent.index('\n#print axioms',proofpos)]
 oldcall='ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedExit.actual196_q_sixteen_five_nine_swapped_r_five_four_paired_exit'
 newcall=PARENT.split('.')[-1]+'.'+OLDNAME
 assert originalproof.count(oldcall)==1
 proof=originalproof.replace(oldcall,newcall,1)
 anchor='  refine ⟨hparent.1,?_⟩\n';assert proof.count(anchor)==1
 proof=proof.replace(anchor,read('PrefixExtraction.lean.inc')+anchor,1)
 final_start='  obtain ⟨hStrict,pairCount,hStop⟩ := hOldSelected selected hSelectedExit\n';assert proof.count(final_start)==1
 oldfinal=proof[proof.index(final_start):];proof=proof[:proof.index(final_start)]+read('FinalProof.lean.inc');write('PublicProof.lean.inc',proof)
 oldopens=parent[parent.index('open DecimalDigits'):parent.index('\n\ntheorem '+OLDNAME)]
 header='import '+PARENT+'\nimport '+GENERIC+'\n\n/- The complete actual13 parent and its SAME paired witness are retained.\n   The original prefix supplies a stronger third-carry room bound. -/\nnamespace '+MODULE+'\n'+oldopens+'\nopen '+GENERIC+'\n\n';write('Header.lean.inc',header)
 source=header+head+proof+'\n#print axioms '+NAME+'\n\nend '+MODULE+'\n';write(SOURCE,source)
 stopexp=sd['expanded_new_result'];terminalexp=pd['expanded_new_profile']
 oldextra='→ k<selected ∧ (∃ pairCount, ('+stopexp+') ∧ ('+terminalexp+'))'
 newextra='→ k<selected ∧ (∃ pairCount, ('+stopexp+') ∧ ('+terminalexp+') ∧ ((k+2*pairCount+1)+2<E))'
 assert pa.count(oldextra)==1
 audit=pa.replace(PARENT,MODULE).replace(OLDNAME,NAME).replace(oldextra,newextra)
 assert audit.replace(newextra,oldextra).replace(MODULE,PARENT).replace(NAME,OLDNAME)==pa
 write('ImportedAudit.lean.txt',audit)
 typ=U.theorem(source,NAME);args,result=U.split_type(typ);oldargs,_=U.split_type(U.theorem(parent,OLDNAME));assert args==oldargs
 names=U.binders(args);example=audit[audit.index('example\n'):audit.index('\n#print axioms')].strip()+'\n'
 ep={'name':NAME,'fully_qualified_name':MODULE+'.'+NAME,'argument_count':len(names),'argument_names':names,'source_type':typ,'complete_audit_example':example,'full_expanded_type':example}
 save('ENDPOINTS.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'imports':[PARENT,GENERIC],'full_endpoint_count':1,'endpoints':[ep],'status':'SOURCE_ONLY_NATIVE_PENDING'})
 save('CONSTRUCTION.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'source_fragments':['Header.lean.inc','PublicHeader.lean.inc','PublicProof.lean.inc'],'parent_argument_bytes':oldargs,'original_header':oldhead,'new_header':head,'old_tail':oldtail,'new_tail':newtail,'original_proof':originalproof,'proof_parent_call':{'before':oldcall,'after':newcall},'proof_prefix_insertion':read('PrefixExtraction.lean.inc'),'proof_prefix_anchor':anchor,'original_final_proof':oldfinal,'new_final_proof':read('FinalProof.lean.inc'),'old_full_audit_extension':oldextra,'new_full_audit_extension':newextra,'entire_header_inverse_exact':True,'entire_audit_inverse_exact':True,'new_domain_premises':0,'selected_rechosen':False,'pairCount_rechosen':False})
 save('CONTEXT_MANIFEST.json',{str(f.relative_to(P/'context')):U.pin(f.read_text()) for f in sorted((P/'context').rglob('*')) if f.is_file()})
 save('PROVENANCE.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'parent_packet':'bdc7bf8f9746ce1922f4f9138f3d91a5d4e7bbf5','generic_packet':'b6d4c5e63354f9a44660123b9d67bbd07b5de1f9','parent_source':U.pin(parent),'parent_audit':U.pin(pa),'exact_original_arguments':names,'new_domain_premises':0,'same_witnesses':['x','r','n','selected','pairCount'],'prefix_source':'Original hp=[1,7,15,11,6,14], projected at0,1,2 by List.getD congruence.','actions':{'native':0,'provider_original':0,'ref_main':0,'new_scalar_table':0,'acceptance_claim':False}})
 write('PROOF.md','# Actual196 paired-stop room at the third carry\n\nThe original13 domain and complete bdc7 terminal conclusion are retained. The only conclusion extension is (k+2*pairCount+1)+2<E at the same selected witness and pairCount.\n\nThe original hp yields u0=1, u1=7 and u2=15 using exact List.getD projections. The original hL gives3<=L. Canonical admissibility, actual U nongrowth, the retained L=E+1 ancestor width, and the same existing MirroredPairedStop supply the new full15 point. No T carry3 or room premise is added.\n\nThe parent is called once. The same x/r/n/selected/pairCount are destructured and returned; the complete terminal profile, selected strict/equality cases, ordered pair history and every prior conclusion remain. The point returns the old stop unchanged together with the stronger room.\n\nSource-header and whole imported-audit inverses are exact and retained in CONSTRUCTION.json. The imported audit keeps every inherited namespace opening, including UniformNineRun. This source and its new generic point are pending independent/native verification; no new native, provider-original, ref or admission action occurs.\n')
 print(json.dumps({'source':U.pin(source),'audit':U.pin(audit),'arguments':len(names)}))
if __name__=='__main__':main()
