from pathlib import Path
import hashlib, importlib.util, json, re

P = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('audit_utils', P/'audit_utils.py')
U = importlib.util.module_from_spec(spec)
spec.loader.exec_module(U)
MODULE = 'P196.Direct196Nongrowth.ElevenFiveFourMirroredOppositeNinePairAncestor'
SOURCE = MODULE.split('.')[-1]+'.lean.txt'
ENDPOINT = 'paired_opposite_nine_ancestor_return'

def read(n): return (P/n).read_text()
def write(n,s): (P/n).write_text(s)
def save(n,x): write(n,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
def declaration(s,n):
    m=re.search(r'(?m)^(?:private )?theorem '+re.escape(n)+r'\b',s)
    assert m,n
    tail=s[m.start():]
    end=re.search(r'\n(?=(?:private theorem|theorem|def|end|#print)\b)',tail)
    return tail[:end.start()+1] if end else tail

def main():
    paired=read('context/PairedFirstExit.lean.txt')
    seven=read('context/SevenFiveReturn.lean.txt')
    following=read('context/BaseOneNineFollowing.lean.txt')
    imports=['P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit']
    opens=['open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization',
           'open '+imports[0]]
    header='import '+imports[0]+'\n\n/- The existing all-nine pair and its selected index remain unchanged.\n   This ancestor-only interface repairs the opposite A9 cut at E8. -/\n'
    header+='namespace '+MODULE+'\n'+'\n'.join(opens)+'\n'
    header+='\n'.join(re.findall(r'(?m)^set_option .+$',paired))+'\n\n'
    write('Header.lean.inc',header)
    origin_map={
        'back_equation':'SevenFiveReturn.lean.txt',
        'growth_identity':'SevenFiveReturn.lean.txt',
        'incoming_a_base':'SevenFiveReturn.lean.txt',
        'shifted_balance':'SevenFiveReturn.lean.txt',
        'incoming_column_balance':'SevenFiveReturn.lean.txt',
        'pair_room_a':'SevenFiveReturn.lean.txt',
        'select_ten':'SevenFiveReturn.lean.txt',
        'select_eight':'SevenFiveReturn.lean.txt',
        'pair_supplies_next_frame':'PairedFirstExit.lean.txt',
        'zero_previous_bound':'BaseOneNineFollowing.lean.txt',
        'next_e_small':'BaseOneNineFollowing.lean.txt'}
    copies={n:{'origin':'context/'+file,'declaration':declaration(read('context/'+file),n),
               'pin':U.pin(declaration(read('context/'+file),n))} for n,file in origin_map.items()}
    write('CopiedHelpers.lean.inc',''.join(x['declaration'] for x in copies.values()))
    save('COPIED_HELPERS.json',copies)
    fragments=['Header.lean.inc','Definitions.lean.inc','CopiedHelpers.lean.inc',
               'NewHelpers.lean.inc','PublicPoint.lean.inc']
    source=''.join(read(x) for x in fragments)+'end '+MODULE+'\n'
    write(SOURCE,source)
    external=U.definitions(paired[paired.index('def MirroredNinePoint'):paired.index('private theorem back_equation')])
    own=U.definitions(read('Definitions.lean.inc'))
    definitions={**external,**own}
    audit_defs,renamings=U.alpha_defs(definitions)
    typ=U.theorem(source,ENDPOINT)
    args,result=U.split_type(typ)
    names=U.binders(args)
    ea,ua=U.expand(args,audit_defs)
    er,ur=U.expand(result,audit_defs)
    expanded=ea+' :\n    '+er
    example='example'+expanded+' := by\n  exact '+MODULE+'.'+ENDPOINT+' '+' '.join(names)+'\n'
    audit='import '+MODULE+'\n\n'+'\n'.join(opens)+'\nopen '+MODULE+'\n'
    audit+='set_option autoImplicit false\n\n'+example+'\n#print axioms '+MODULE+'.'+ENDPOINT+'\n'
    write('ImportedAudit.lean.txt',audit)
    endpoint={'name':ENDPOINT,'fully_qualified_name':MODULE+'.'+ENDPOINT,
              'argument_count':len(names),'argument_names':names,'source_type':typ,
              'expanded_type':expanded,'unfolded_definitions':list(dict.fromkeys(ua+ur)),
              'complete_audit_example':example}
    save('ENDPOINTS.json',{'module':MODULE,'imports':imports,'source':U.pin(source),
                          'audit':U.pin(audit),'full_endpoint_count':1,'endpoints':[endpoint],
                          'status':'SOURCE_ONLY_NATIVE_PENDING'})
    save('CONSTRUCTION.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),
                              'source_fragments':fragments,'external_definitions':external,
                              'own_definitions':own,'audit_definitions':audit_defs,
                              'audit_local_binder_renamings':renamings,
                              'entire_input_pair_returned':True,'same_selected_index':True,
                              'new_witnesses':0,'new_scalar_enumeration':False})
    save('CONTEXT_MANIFEST.json',{str(f.relative_to(P/'context')):U.pin(f.read_text())
                                 for f in sorted((P/'context').rglob('*')) if f.is_file()})
    accepted=json.loads(read('context/PairedOriginProvenance.json'))['accepted_suppliers']
    save('PROVENANCE.json',{
        'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),
        'accepted_paired_supplier':accepted['five_four_mirrored_paired_first_exit2'],
        'accepted_seven_five_source':U.pin(seven),
        'copied_source_only_helpers':{
            'packet':'9c7d48e66d4e8bf50b65ecf97ed0728da5f22fda',
            'source':U.pin(following),
            'helpers':['zero_previous_bound','next_e_small'],
            'qualification':'Literal private arithmetic bodies are part of this new uncompiled target. No admission of their source-only module is inferred.'},
        'new_proof_scope':'One actual A/E pair balance, conditional on the complete existing MirroredPairRecord and older-A room.',
        'input_origin':'The exceptional E8/A9/back0/inner0/nextlow1 result is retained by physical_eight_one_nine_following. The initial first all-nine cycle itself is owned by Root.',
        'excluded_substitution':'Modes82d703 requires next E3/E12 and cannot consume the E1/E10 first half of this all-nine pair.',
        'actions':{'native':0,'provider_original':0,'refs_main':0,'new_assignment_search':0,
                   'new_U_T_R_table':0,'acceptance_claim':False}})
    print(json.dumps({'source':U.pin(source),'audit':U.pin(audit),'arguments':len(names)}))

if __name__=='__main__': main()
