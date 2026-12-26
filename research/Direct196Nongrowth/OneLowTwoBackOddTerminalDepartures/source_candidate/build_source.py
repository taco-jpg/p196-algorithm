#!/usr/bin/env python3
"""Construct strict terminal departure source and complete literal full4 audits."""
import argparse,json,re
from pathlib import Path
from data_parser import pin,decls,binders,expand
import make_points

MODULE='P196.Direct196Nongrowth.OneLowTwoBackOddTerminalDepartures'
PARENT='P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor'
THREE='P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance'
NOTEN='P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen'
PUBLIC=['actual_low_zero_one_zero_back_one_zero_zero',
 'actual_low_zero_one_one_back_one_one_zero',
 'physical_strict_odd_terminal_successor','selected_odd_one_ten_terminal_departures']
COPIES={'context/Parent.lean.txt':[
 'back_equation','growth_identity','incoming_a_base','matched_balance','matched_incoming',
 'grown_width_lt','predecessor_successor','strict_of_le_ne','strict_departure_rows',
 'matched_cases','same_selected_cover'],
 'context/ThreeAdvance.lean.txt':['three_range','three_strict','three_selected','three_offset']}
OPENS=['DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization',
 'P196.Direct196Nongrowth.OneLowTwoBackBoundary',
 'P196.Direct196Nongrowth.OneLowTwoBackOddDeparture',
 'P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine',
 'P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight',
 'P196.Direct196Nongrowth.OneLowTwoBackOddEightNineReturn',PARENT,THREE]

def alpha_definitions(definitions):
    result={};renamings={}
    corpus='\n'.join(body for _,body in definitions.values())
    for name,(parameters,body) in definitions.items():
      locals_=list(dict.fromkeys(re.findall(r'(?:\blet\s+|[∀∃]\s*)([A-Za-z_][A-Za-z_0-9]*)',body)))
      if set(parameters)&set(locals_):
        raise ValueError('shadowed formal requires scoped alpha conversion: '+name)
      mapping={n:'audit_'+name+'_'+n for n in locals_}
      if any(re.search(r'\b'+re.escape(v)+r'\b',corpus) for v in mapping.values()):
        raise ValueError('audit binder collision')
      changed=re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda m:mapping.get(m[0],m[0]),body)
      result[name]=(parameters,changed);renamings[name]=mapping
    return result,renamings

def build(root):
    read=lambda n:(root/n).read_text()
    write=lambda n,s:(root/n).write_text(s)
    save=lambda n,v:write(n,json.dumps(v,ensure_ascii=False,indent=2)+'\n')
    make_points.build(root)
    copied={};origins={}
    for path,names in COPIES.items():
      content=read(path);parsed=decls(content)
      for name in names:
        assert name not in copied
        copied[name]=parsed[name]['text'];origins[name]={'path':path,'source':pin(content)}
    write('CopiedHelpers.lean.inc','\n'.join(copied.values()))
    save('COPIED_HELPERS.json',{'bodies':copied,'origins':origins})
    parent=decls(read('context/Parent.lean.txt'))
    old=parent['selected_odd_eight_one_ten_corridor']
    args,premises,result=binders(old['header'])
    addition='''(u (i+1)=8 → i+2<selected →
    let m := ((i+1)+1)+1
    ∀ count, OddOneTenStop e u E L m selected count →
      let p := (m+2*count)+1
      p<selected → OddTerminalSuccessor e u E L p selected)'''
    newtype=premises+'\n  ('+result.strip()+') ∧\n  '+addition
    write('Selected.lean.inc','theorem '+PUBLIC[-1]+'\n    '+newtype+' := by\n'+read('SelectedProof.lean.inc')+'\n')
    header='import '+PARENT+'\nimport '+THREE+'\nimport '+NOTEN+'\n\n'
    header+='/-! Strict U4/U5/U6 stops after the finite E1/E10 same-mask corridor.\n'
    header+='U4 reuses the exact001/010 point; U6 forces the SAME selected Q10 next column. -/\n'
    header+='namespace '+MODULE+'\n'+''.join('open '+m+'\n' for m in OPENS)
    header+='set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n'
    parts=['Definitions.lean.inc','CopiedHelpers.lean.inc','Scalar.lean.inc',
      'Private.lean.inc','Physical.lean.inc','Transport.lean.inc','Selected.lean.inc']
    source=header+'\n'.join(read(n) for n in parts)+'\nend '+MODULE+'\n'
    write('OneLowTwoBackOddTerminalDepartures.lean.txt',source)
    parsed=decls(source)
    inherited=json.loads(read('context/ParentConstruction.json'))
    known={n:(v['parameters'],v['body']) for n,v in inherited['source_definitions'].items()}
    supplier=decls(read('context/ThreeAdvance.lean.txt'))
    for n in ['ThreeNextRows','ThreeStrictRows','ThreeExitRows']:
      known[n]=(binders(supplier[n]['header'])[0],supplier[n]['body'])
    for name,decl in parsed.items():
      if decl['kind']=='def':known[name]=(binders(decl['header'])[0],decl['body'])
    auditknown,alpha=alpha_definitions(known);endpoints=[]
    for name in PUBLIC:
      h=parsed[name]['header'];arguments=binders(h)[0];full,order=expand(h,auditknown)
      example='example '+full+' := by\n  simpa only ['+','.join(order)+'] using ('+MODULE+'.'+name+' '+' '.join(arguments)+')\n'
      endpoints.append({'name':name,'fully_qualified_name':MODULE+'.'+name,
        'argument_count':len(arguments),'argument_names':arguments,'source_type':h,
        'expanded_type':full,'unfolded_definitions':order,'complete_audit_example':example})
    audit='import '+MODULE+'\n\n'+''.join('open '+m+'\n' for m in OPENS)
    audit+='open '+MODULE+'\nset_option autoImplicit false\n\n'
    audit+='\n'.join(e['complete_audit_example'] for e in endpoints)+'\n'
    audit+=''.join('#print axioms '+e['fully_qualified_name']+'\n' for e in endpoints)
    write('ImportedAudit.lean.txt',audit)
    save('ENDPOINTS.json',{'module':MODULE,'source':pin(source),'audit':pin(audit),
      'imports':[PARENT,THREE,NOTEN],'full_endpoint_count':len(PUBLIC),'endpoints':endpoints,
      'status':'SOURCE_ONLY_NATIVE_PENDING'})
    save('CONSTRUCTION.json',{'module':MODULE,'header':header,'parts':parts,
      'part_pins':{n:pin(read(n)) for n in parts},'parent_arguments':args,
      'literal_parent_premises':premises,'literal_parent_conclusion':result,
      'literal_new_consequence':addition,
      'source_definitions':{n:{'parameters':p,'body':b} for n,(p,b) in known.items()},
      'audit_definitions':{n:{'parameters':p,'body':b} for n,(p,b) in auditknown.items()},
      'audit_local_binder_renamings':alpha,'source':pin(source),'audit':pin(audit)})
    print(json.dumps({'source':pin(source),'audit':pin(audit),
      'arguments':[e['argument_count'] for e in endpoints],'literal_helpers':len(copied)}))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('root',nargs='?',default='.')
    build(Path(ap.parse_args().root))
