from pathlib import Path
import json,re,importlib.util
P=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('audit_utils',P/'audit_utils.py');U=importlib.util.module_from_spec(spec);spec.loader.exec_module(U)
MODULE='P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedStopThreeRoom'
SOURCE=MODULE.split('.')[-1]+'.lean.txt'
def read(n):return(P/n).read_text()
def write(n,s):(P/n).write_text(s)
def save(n,x):write(n,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def declaration(s,n):
 m=re.search(r'(?m)^(?:private )?theorem '+re.escape(n)+r'\b',s);assert m,n
 tail=s[m.start():];end=re.search(r'\n(?=(?:private theorem|theorem|def|end|#print)\b)',tail)
 return tail[:end.start()+1] if end else tail
def main():
 paired=read('context/PairedFirstExit.lean.txt');prefix=read('context/CompiledPrefixParent.lean.txt')
 imports=['P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit'];opens=['open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization','open '+imports[0]]
 header='import '+imports[0]+'\n\n/- The original paired stop is retained. Its actual reflected T cut\n   excludes the third-carry boundary using the leading digits 1, 7, 15. -/\nnamespace '+MODULE+'\n'+'\n'.join(opens)+'\n'+'\n'.join(re.findall(r'(?m)^set_option .+$',paired))+'\n\n';write('Header.lean.inc',header)
 helpers=['ng_emission','prefix_one_seven_t_carry_two'];copied=''.join(declaration(prefix,n) for n in helpers);write('CopiedHelpers.lean.inc',copied)
 save('COPIED_HELPERS.json',{n:{'origin':'context/CompiledPrefixParent.lean.txt','declaration':declaration(prefix,n),'pin':U.pin(declaration(prefix,n))} for n in helpers})
 fragments=['Header.lean.inc','CopiedHelpers.lean.inc','PrefixThree.lean.inc','PublicPoint.lean.inc'];source=''.join(read(x) for x in fragments)+'end '+MODULE+'\n';write(SOURCE,source)
 external=U.definitions(paired[paired.index('def MirroredNinePoint'):paired.index('private theorem back_equation')]);auditdefs,renamings=U.alpha_defs(external)
 name='paired_stop_two_successors_below_ancestor';typ=U.theorem(source,name);args,result=U.split_type(typ);names=U.binders(args);ea,ua=U.expand(args,auditdefs);er,ur=U.expand(result,auditdefs);expanded=ea+' :\n    '+er
 example='example'+expanded+' := by\n  exact '+MODULE+'.'+name+' '+' '.join(names)+'\n';audit='import '+MODULE+'\n\n'+'\n'.join(opens)+'\nopen '+MODULE+'\nset_option autoImplicit false\n\n'+example+'\n#print axioms '+MODULE+'.'+name+'\n';write('ImportedAudit.lean.txt',audit)
 ep={'name':name,'fully_qualified_name':MODULE+'.'+name,'argument_count':len(names),'argument_names':names,'source_type':typ,'expanded_type':expanded,'unfolded_definitions':list(dict.fromkeys(ua+ur)),'complete_audit_example':example}
 save('ENDPOINTS.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'imports':imports,'full_endpoint_count':1,'endpoints':[ep],'status':'SOURCE_ONLY_NATIVE_PENDING'})
 save('CONSTRUCTION.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'source_fragments':fragments,'external_definitions':external,'own_definitions':{},'audit_definitions':auditdefs,'audit_local_binder_renamings':renamings,'public_stop_preserved_verbatim':True,'new_witnesses':0})
 save('CONTEXT_MANIFEST.json',{str(f.relative_to(P/'context')):U.pin(f.read_text()) for f in sorted((P/'context').rglob('*')) if f.is_file()})
 accepted=json.loads(read('context/PairedOriginProvenance.json'))['accepted_suppliers']['five_four_mirrored_paired_first_exit2']
 save('PROVENANCE.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'accepted_paired_supplier':accepted,'literal_private_origin_packet':'db06cfe8322911500b65bca18177adb6bc165201','literal_private_origin_status':'Saved source compile/replay passed; whole audit timed out. No admission of that actual parent is inferred.','held_public_supplier_check':'No exact carry-at-three public supplier was located in the held Lean sources by the bounded name/signature lookup. The existing folded-emission API and literal prefix carry-at-two helper are reused.','new_mathematical_fact':'The actual T carry at3 is1; the retained T-back0 at the same paired stop excludes p+2=E.','actions':{'native':0,'provider_original':0,'ref_main':0,'new_scalar_table':0,'acceptance_claim':False}})
 write('PROOF.md','# Paired-stop third-carry room\n\nLet p=k+2*pairCount+1. The existing paired stop already gives p+1<E and the actual T reflected carry at L-p equal to0.\n\nThe exact prior prefix helper gives carry T2=1 from u0=1 and u1=7. The same leading digits give carry u2=0. Applying the Foundation folded-emission identity at column2, u2=15 and the actual inner carry bound0..1 give T2 between10 and11. Consequently carry T3=(T2+1)/10=1. No T-growth or extra carry premise is required.\n\nSince p+1<E, p+2<=E. Equality p+2=E would identify L-p with3 because L=E+1, contradicting the two actual T carry values. Thus p+2<E. The original MirroredPairedStop is returned unchanged, with the same selected index and pairCount.\n\nThe full15 audit expands the complete stop in both premise and conclusion. No new witness, scalar census, transport of an E ancestor, U12 bound, native process, provider acquisition or ref action occurs. The source is a new pending candidate.\n')
 print(json.dumps({'source':U.pin(source),'audit':U.pin(audit),'arguments':len(names)}))
if __name__=='__main__':main()
