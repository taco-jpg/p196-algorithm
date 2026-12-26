from pathlib import Path
import json,re,importlib.util
P=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('audit_utils',P/'audit_utils.py');U=importlib.util.module_from_spec(spec);spec.loader.exec_module(U)
MODULE='P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedPrefixExit'
SOURCE=MODULE.split('.')[-1]+'.lean.txt'
def read(n):return(P/n).read_text()
def write(n,s):(P/n).write_text(s)
def save(n,x):write(n,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def declaration(s,n):
 m=re.search(r'(?m)^(?:private )?theorem '+re.escape(n)+r'\b',s);assert m,n
 tail=s[m.start():];end=re.search(r'\n(?=(?:private theorem|theorem|def|end|#print)\b)',tail)
 return tail[:end.start()+1] if end else tail
def main():
 original=read('context/PairedFirstExit.lean.txt')
 imports=['P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit']
 opens=['open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization','open '+imports[0]]
 header='import '+imports[0]+'\n\n/- Literal finite-proof export using exactly its consumed selected-prefix fields.\n   No Q/S/Z cuts are asserted or synthesized. -/\nnamespace '+MODULE+'\n'+'\n'.join(opens)+'\n'+'\n'.join(re.findall(r'(?m)^set_option .+$',original))+'\n\n'
 write('Header.lean.inc',header)
 names=['exit_not_nine','rank_drops_two','shifted_pair_index','advance_start','previous_pair_before_selected','strictly_before','beyond_two_columns','empty_initial_interval','two_nine_columns_before_selected','pair_supplies_next_frame']
 copied=''.join(declaration(original,n) for n in names);write('CopiedHelpers.lean.inc',copied)
 records={n:{'origin':'context/PairedFirstExit.lean.txt','declaration':declaration(original,n),'pin':U.pin(declaration(original,n))} for n in names};save('COPIED_HELPERS.json',records)
 old=declaration(original,'mirrored_paired_first_non_nine')
 changes=[('theorem mirrored_paired_first_non_nine','theorem mirrored_paired_first_non_nine_from_prefix'),('MirroredSelectedExit','MirroredSelectedPrefix'),('hSelected.2.2.2.2.2.2.2.2.2.2','hSelected.2.2.2')]
 new=old;edits=[]
 for a,b in changes:
  count=new.count(a);assert count==(2 if a=='MirroredSelectedExit' else 1),(a,count)
  new=new.replace(a,b);edits.append({'before':a,'after':b,'count':count})
 write('PublicPoint.lean.inc',new)
 save('EXPORT_DELTA.json',{'origin_source':U.pin(original),'original_declaration':old,'new_declaration':new,'exact_replacements':edits,'unchanged_finite_body':old[old.index('  have hgo :'):old.index('  exact ⟨hSelected,')],'certificate_fields_retained':['start<=selected','selected<L','selected Q10/11/14','Q9 prefix'],'certificate_fields_not_asserted':['previous Q9','six Q/S/Z carry cuts'],'new_scalar_proofs':0})
 source=header+read('Definitions.lean.inc')+copied+new+'end '+MODULE+'\n';write(SOURCE,source)
 external=U.definitions(original[original.index('def MirroredNinePoint'):original.index('private theorem back_equation')]);own=U.definitions(read('Definitions.lean.inc'))
 auditdefs,renamings=U.alpha_defs({**external,**own})
 name='mirrored_paired_first_non_nine_from_prefix';typ=U.theorem(source,name);args,result=U.split_type(typ);argnames=U.binders(args)
 ea,ua=U.expand(args,auditdefs);er,ur=U.expand(result,auditdefs);expanded=ea+' :\n    '+er
 example='example'+expanded+' := by\n  exact '+MODULE+'.'+name+' '+' '.join(argnames)+'\n'
 audit='import '+MODULE+'\n\n'+'\n'.join(opens)+'\nopen '+MODULE+'\nset_option autoImplicit false\n\n'+example+'\n#print axioms '+MODULE+'.'+name+'\n';write('ImportedAudit.lean.txt',audit)
 ep={'name':name,'fully_qualified_name':MODULE+'.'+name,'argument_count':len(argnames),'argument_names':argnames,'source_type':typ,'expanded_type':expanded,'unfolded_definitions':list(dict.fromkeys(ua+ur)),'complete_audit_example':example}
 save('ENDPOINTS.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'imports':imports,'full_endpoint_count':1,'endpoints':[ep],'status':'SOURCE_ONLY_NATIVE_PENDING'})
 save('CONSTRUCTION.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'source_fragments':['Header.lean.inc','Definitions.lean.inc','CopiedHelpers.lean.inc','PublicPoint.lean.inc'],'external_definitions':external,'own_definitions':own,'audit_definitions':auditdefs,'audit_local_binder_renamings':renamings,'copied_helpers':names,'literal_finite_proof_origin':U.pin(original),'export_delta':'EXPORT_DELTA.json'})
 accepted=json.loads(read('context/OriginalSupplierProvenance.json'))['accepted_suppliers']['five_four_mirrored_paired_first_exit2']
 save('PROVENANCE.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'accepted_origin':accepted,'new_module_status':'SOURCE_ONLY_NATIVE_PENDING','mathematical_delta':'Only the unused selected-certificate fields are removed. The finite induction, physical pair call, rank, ordered history, strict/equality alternatives and frontier-room call are literal origin bytes.','public_domain':'Original20 argument order; the selected argument is the exact four-field prefix record actually consumed.','actions':{'native':0,'provider_original':0,'ref_main':0,'new_scalar_table':0,'acceptance_claim':False}})
 save('CONTEXT_MANIFEST.json',{str(f.relative_to(P/'context')):U.pin(f.read_text()) for f in sorted((P/'context').rglob('*')) if f.is_file()})
 write('PROOF.md','# Selected-prefix finite proof export\n\nThe original accepted public theorem takes a selected-exit certificate containing Q/S/Z carry fields. The original25/32 caller does not retain those fields. This module does not manufacture that stronger certificate. It exposes the exact accepted finite proof using the four consumed prefix fields.\n\nThe ten private helpers are literal copies. The full finite induction, including the public room call, the exact23-argument physical pair call, the two-column rank decrease, every ordered earlier pair and point, and both final-position alternatives is byte-identical. The declaration changes only its name, the two certificate-type references, and the final prefix projection. The exact inverse is in EXPORT_DELTA.json.\n\nThis is a new source module requiring independent/native verification. The original accepted module remains unchanged. No new scalar proof, orbit realization, native run, provider read, or ref action is claimed.\n')
 print(json.dumps({'source':U.pin(source),'audit':U.pin(audit),'arguments':len(argnames)}))
if __name__=='__main__':main()
