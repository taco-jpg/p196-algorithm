from pathlib import Path
import json,re,importlib.util
P=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('audit_utils',P/'audit_utils.py');U=importlib.util.module_from_spec(spec);spec.loader.exec_module(U)
MODULE='P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopFrontier'
SOURCE='OneLowTwoBackBaseOneStopFrontier.lean.txt'
def read(n):return(P/n).read_text()
def write(n,s):(P/n).write_text(s)
def save(n,x):write(n,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def declaration(s,n):
 m=re.search(r'(?m)^(?:private )?theorem '+re.escape(n)+r'\b',s);assert m,n
 tail=s[m.start():];end=re.search(r'\n(?=(?:private theorem|theorem|def|end)\b)',tail)
 return tail[:end.start()+1] if end else tail
def change_body(s,replacements):
 records=[]
 for old,new,count in replacements:
  assert s.count(old)==count,(old,s.count(old),count)
  s=s.replace(old,new,1);records.append({'before':old,'after':new,'occurrences_before':count})
 return s,records
def private_successor(source,oldname,newname,replacements):
 original=declaration(source,oldname);typ=U.theorem(source,oldname);args,result=U.split_type(typ)
 original_body=original.split(':= by',1)[1]
 body,edits=change_body(original_body,replacements)
 newargs=args.replace('(hSelectedRoom : selected<E)','(hSelectedRoom : selected<L)')+'\n    (hFirst : u 0=1)'
 assert newargs!=args
 new='private theorem '+newname+newargs+' :\n  '+result+' := by'+body
 return new,{'original_name':oldname,'new_name':newname,'original_declaration':original,'original_type':typ,'original_arguments':args,'new_arguments':newargs,'unchanged_result':result,'original_body':original_body,'new_body':body,'body_replacements':edits,'new_declaration':new}

def main():
 base=read('context/BaseOneStop.lean.txt');four=read('context/OddFourFourNine.lean.txt');seven=read('context/OddSevenEight.lean.txt')
 opens=re.findall(r'(?m)^open .+$',base)+['open P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopReturn','open P196.Direct196Nongrowth.OneLowTwoBackNineEndpointFrame']
 header='import P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopReturn\nimport P196.Direct196Nongrowth.OneLowTwoBackNineEndpointFrame\n\n/- Existing U4 successor profiles extended through the ancestor endpoint.\n   Only actual reflected low-index carries replace the former room assumption. -/\n\nnamespace '+MODULE+'\n'+'\n'.join(opens)+'\n'+'\n'.join(re.findall(r'(?m)^set_option .+$',base))+'\n\n'
 write('Header.lean.inc',header)
 oldtype=U.theorem(seven,'selected_odd_seven_eight_following');oldresult=U.split_type(oldtype)[1]
 inherited='def BaseOneAdvancedComplete\n    (e u : Nat → Nat) (E L currentStop selected : Nat) : Prop :=\n  '+re.sub(r'\bi\b','currentStop',oldresult)+'\n\n'
 write('InheritedDefinitions.lean.inc',inherited)
 helper_names=['back_equation','growth_identity','incoming_a_base','matched_balance','matched_incoming','four_seven_fields','four_eight_strict_fields','seven_bounds','seven_strict_values','seven_exit_values','eight_value','seven_offset','grown_width_lt','after_two_ge','successor_rank','predecessor_successor','strict_of_le_ne','nine_before_selected','same_selected_cover','eight_aliases']
 copied=''.join(declaration(seven,n) for n in helper_names);write('CopiedHelpers.lean.inc',copied)
 records={n:{'origin':'context/OddSevenEight.lean.txt','declaration':declaration(seven,n),'pin':U.pin(declaration(seven,n))} for n in helper_names};save('COPIED_HELPERS.json',records)
 four_new,four_record=private_successor(four,'selected_odd_four_four_nine','selected_odd_four_four_nine_with_first',[
  ('have hSelectedL : selected<L := by omega','have hSelectedL : selected<L := hSelectedRoom',1),
  ('have hKE : k<E := Nat.lt_of_le_of_lt hKLe hSelectedRoom','have hKE : k<E := one_or_successor_back_is_interior u E L k hu hEL\n    hU0 hFirst (by omega) (Or.inl hUBK)',1)])
 seven_new,seven_record=private_successor(seven,'selected_odd_seven_eight_following','selected_odd_seven_eight_with_first',[
  ('have hParent := selected_odd_four_four_nine e u E L i selected','have hParent := selected_odd_four_four_nine_with_first e u E L i selected',1),
  ('hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit','hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit hFirst',1),
  ('have hKE : k<E := Nat.lt_of_le_of_lt hKLe hSelectedRoom','have hKE : k<E := one_or_successor_back_is_interior u E L k hu hEL\n      hU0 hFirst (by omega) (Or.inr hTBK)',2),
  ('have hKE : k<E := Nat.lt_of_le_of_lt hKLe hSelectedRoom','have hKE : k<E := one_or_successor_back_is_interior u E L k hu hEL\n      hU0 hFirst (by omega) (Or.inl hUBK)',1)])
 write('GeneralizedFour.lean.inc',four_new+'\n');write('GeneralizedSevenEight.lean.inc',seven_new+'\n')
 save('ROOM_DELTA.json',{'four':four_record,'seven_eight':seven_record,'domain_change':'The private supplier adapters replace selected<E by selected<L and take the actual leading digit u0=1. The public point keeps its previous25 domain and adds u0=1 only as a conclusion guard.','scalar_step_changes':0})
 parenttype=U.theorem(base,'selected_base_one_stop_return');args,_=U.split_type(parenttype)
 public='theorem selected_base_one_stop_frontier'+args+' :\n    BaseOneStopFrontier e u E L origin currentStop selected := by\n'+read('PublicProof.lean.inc')+'\n';write('PublicPoint.lean.inc',public)
 fragments=['Header.lean.inc','InheritedDefinitions.lean.inc','Definitions.lean.inc','CopiedHelpers.lean.inc','Room.lean.inc','GeneralizedFour.lean.inc','GeneralizedSevenEight.lean.inc','FrontierProof.lean.inc','PublicPoint.lean.inc']
 source=''.join(read(n) for n in fragments)+'end '+MODULE+'\n';write(SOURCE,source)
 bc=json.loads(read('context/BaseOneConstruction.json'));external={**bc['external_definitions'],**bc['own_definitions']};own=U.definitions(inherited+read('Definitions.lean.inc'))
 defs={**external,**own};audit_defs,renamings=U.alpha_defs(defs);endpoints=[];examples=[]
 for match in re.finditer(r'(?m)^theorem (\w+)\b',source):
  name=match[1];typ=U.theorem(source,name);args,result=U.split_type(typ);names=U.binders(args)
  fullargs,useda=U.expand(args,audit_defs);fullresult,usedr=U.expand(result,audit_defs);expanded=fullargs+' :\n    '+fullresult
  example='example'+expanded+' := by\n  exact '+MODULE+'.'+name+' '+' '.join(names)+'\n'
  endpoints.append({'name':name,'fully_qualified_name':MODULE+'.'+name,'argument_count':len(names),'argument_names':names,'source_type':typ,'expanded_type':expanded,'unfolded_definitions':list(dict.fromkeys(useda+usedr)),'complete_audit_example':example});examples.append(example)
 audit='import '+MODULE+'\n\n'+'\n'.join(opens)+'\nopen '+MODULE+'\nset_option autoImplicit false\n\n'+'\n'.join(examples)+'\n'+''.join('#print axioms '+x['fully_qualified_name']+'\n' for x in endpoints)
 write('ImportedAudit.lean.txt',audit)
 save('ENDPOINTS.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'imports':re.findall(r'(?m)^import (.+)$',source),'full_endpoint_count':len(endpoints),'endpoints':endpoints,'status':'SOURCE_ONLY_NATIVE_PENDING'})
 save('CONSTRUCTION.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'source_fragments':fragments,'parent_type':parenttype,'advanced_supplier_type':oldtype,'external_definitions':external,'own_definitions':own,'audit_definitions':audit_defs,'audit_local_binder_renamings':renamings,'copied_helpers':helper_names,'room_delta':'ROOM_DELTA.json'})
 print(json.dumps({'source':U.pin(source),'audit':U.pin(audit),'argument_counts':[e['argument_count'] for e in endpoints]}))
if __name__=='__main__':main()
