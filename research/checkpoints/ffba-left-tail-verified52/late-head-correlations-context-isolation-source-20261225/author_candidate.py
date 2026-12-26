from pathlib import Path
import hashlib,json,re,difflib
B=Path('/workspace/library-files/.p196-ffba-runtime39-private')
NAME='RootEightThirteenTwelveLateHeadCorrelations'
OLD=B/'root49/late_rows_repair'/f'{NAME}.lean'
HERE=B/'source_repairs51/late_rows_context_isolation'
HERE.mkdir(parents=True,exist_ok=False)
old=OLD.read_text();H=lambda t:hashlib.sha256(t.encode()).hexdigest()
assert H(old)=='353692ffbfc57acca1ec4a096ab9704107922462f1cff79341ef277f5b1aaa1c'
new=old;changes=[]
def replace(label,before,after,count=1):
 global new
 assert new.count(before)==count,(label,new.count(before))
 new=new.replace(before,after)
 changes.append({'label':label,'before':before,'after':after,'count':count})
helpers="""private theorem scalar_carry_cases (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by
  omega

private theorem scalar_mod_pair_le_eighteen (a b : Nat) :
    a%10+b%10≤18 := by
  have ha := Nat.mod_lt a (by decide : 0<10)
  have hb := Nat.mod_lt b (by decide : 0<10)
  omega

private theorem scalar_four_pad (w k : Nat) (hw : w≤18) (hk : k≤1) :
    (w+k)/10≤1 ∧ (4+(w+k)/10)%10=4+(w+k)/10 := by
  have hq : (w+k)/10≤1 := by omega
  have hp : 4+(w+k)/10<10 := by omega
  exact ⟨hq,Nat.mod_eq_of_lt hp⟩

"""
replace('three_small_context_private_helpers','private theorem scalar_late_rows',helpers+'private theorem scalar_late_rows')
for var in ('c','e','n','k'):
 replace('bounded_bit_'+var,f'  have h{var}01 : {var}=0 ∨ {var}=1 := by omega',f'  have h{var}01 : {var}=0 ∨ {var}=1 := scalar_carry_cases {var} h{var}')
replace('mod_sum_bound_without_word_context',"""        have hw : w≤18 := by
          have h1 := Nat.mod_lt (t+1) (by decide : 0<10)
          have h2 := Nat.mod_lt (t+n) (by decide : 0<10)
          dsimp only [w]
          omega""","""        have hw : w≤18 := scalar_mod_pair_le_eighteen (t+1) (t+n)""")
replace('quotient_pad_without_word_context',"""        have hwrbit : (w+k)/10≤1 := by omega
        have hpad : (4+(w+k)/10)%10=4+(w+k)/10 :=
          Nat.mod_eq_of_lt (by omega)""","""        obtain ⟨hwrbit,hpad⟩ := scalar_four_pad w k hw hk""")
accepted=B/'continuation544/lean/P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwelveOneThirteenTwelveHeads.lean'
accepted_text=accepted.read_text()
start=accepted_text.index('  have hfixed : p=15')
end=accepted_text.index('  obtain ⟨hp15,hb13,ha7,hx6,hk0⟩ := hfixed',start)
accepted_fixed=accepted_text[start:end]
start=old.index('  have hfixed : p=15')
end=old.index('  obtain ⟨hp15,hb13,ha7,hx6,hk0⟩ := hfixed',start)
replace('accepted_exact_FourB12Fronts_projections',old[start:end],accepted_fixed)
replace('two_actual_p15_not_p11_contradictions',"""      omega
    ""","""      have hbad : (15:Nat)=11 := hp15.symm.trans hp11
      exact False.elim ((by decide : (15:Nat)≠11) hbad)
    """,2)
replace('four_actual_HeadTwoFourThirdState_projections',"""    rcases hstates with h0|h1|h2|h3 <;> omega""","""    rcases hstates with h0|h1|h2|h3
    · exact Or.inl h0.1
    · exact Or.inl h1.1
    · exact Or.inr (Or.inl h2.1)
    · exact Or.inr (Or.inr h3.1)""")
restored=new
for change in reversed(changes):
 assert restored.count(change['after'])==change['count'],change['label']
 restored=restored.replace(change['after'],change['before'])
assert restored==old
def headers(text):
 out={}
 for m in re.finditer(r'(?m)^(?:private )?theorem ([A-Za-z0-9_]+)',text):
  stop=text.index(':= by',m.start())+5;out[m.group(1)]=text[m.start():stop]
 return out
oldheads=headers(old);newheads=headers(new)
assert all(newheads[k]==v for k,v in oldheads.items())
for marker in ('abbrev NineLateRows','abbrev LateBSecond'):
 a=old.index(marker);z=old.index('\n\n',a);assert old[a:z] in new
assert re.findall(r'^import .+$',new,re.M)==re.findall(r'^import .+$',old,re.M)
assert re.findall(r'^set_option .+$',new,re.M)==re.findall(r'^set_option .+$',old,re.M)
assert re.findall(r'^#print axioms .+$',new,re.M)==re.findall(r'^#print axioms .+$',old,re.M)
p=HERE/(NAME+'.lean');p.write_text(new)
(HERE/'history').mkdir()
(HERE/'history/original353692.lean.txt').write_text(old)
receipt=B/'late_rows353692_50/verification/P196_UniformCapLeftTailDynamics_RootEightThirteenTwelveLateHeadCorrelations/20261226T001227316179Z/receipt.json'
raw=receipt.read_bytes();assert hashlib.sha256(raw).hexdigest()=='f0849dcb115dbdbd6d939aba66050305db616f269f88f9a755262ee0418f5dae'
(HERE/'history/original_receipt.json').write_bytes(raw)
log=(receipt.parent/'compile.log').read_bytes();assert log==b''
(HERE/'history/original_compile.log').write_bytes(log)
(HERE/'history/prior353692_peer.json').write_bytes((B/'source_reviews49/late_rows353692_final/review.json').read_bytes())
(HERE/'support').mkdir()
(HERE/'support/accepted_heads0a.lean.txt').write_bytes(accepted.read_bytes())
state=B/'continuation544/lean/P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwoFourPrefix.lean'
(HERE/'support/HeadTwoFourThirdState.lean.txt').write_bytes(state.read_bytes())
front=B/'continuation544/lean/P196/UniformCapLeftTailDynamics/RootEightPhaseSevenNextFronts.lean'
(HERE/'support/FourB12Fronts.lean.txt').write_bytes(front.read_bytes())
(HERE/'source_delta.diff').write_text(''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='original353692.lean',tofile=p.name)))
meta={'schema':'p196-proof-context-isolation-source-candidate/v1','status':'SOURCE_ONLY_UNCOMPILED','module':'P196.UniformCapLeftTailDynamics.'+NAME,'old_source_sha256':H(old),'new_source_sha256':H(new),'new_source_bytes':len(new.encode()),'original_compile_exit_code':-9,'original_compile_seconds':666.3772055839945,'original_compile_log_bytes':0,'original_receipt_sha256':'f0849dcb115dbdbd6d939aba66050305db616f269f88f9a755262ee0418f5dae','failure_cause':'UNLOCALIZED','proof_performance_hypothesis':'Remove irrelevant nonlinear and complete-word hypotheses from elementary arithmetic obligations; reuse direct accepted predicate projections.','old_declaration_headers_exact':True,'old_predicates_exact':True,'all_imports_options_public_endpoints_exact':True,'exact_inverse':True,'scalar_eighty_ground_cases_unchanged':True,'actual_inlets_full_words_and_terminals_unchanged':True,'native_calls':0,'accepted_proof_calls':0,'changes':changes}
(HERE/'source_only_validation.json').write_text(json.dumps(meta,indent=2,ensure_ascii=False)+'\n')
(HERE/'complete_headers.json').write_text(json.dumps({'old':oldheads,'new':newheads},indent=2,ensure_ascii=False)+'\n')
(HERE/'author_candidate.py').write_text(Path(__file__).read_text())
print(json.dumps({'source_sha256':H(new),'bytes':len(new.encode()),'change_groups':len(changes),'old_headers':len(oldheads),'new_private_helpers':len(newheads)-len(oldheads),'exact_inverse':True,'path':str(p),'native_calls':0}))
