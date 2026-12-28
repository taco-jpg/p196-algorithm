function checkSixOneClosed(api,H,reuse,prior,rootNative){
 const checks=[];const add=(name,pass)=>checks.push({name,pass:!!pass});
 for(const s of api.whole_sources)add("whole "+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));
 for(const r of [...api.own,...api.called]){
  const s=api.whole_sources.find(t=>t.module===r.module);
  add("source "+r.qualified_name,!!s&&r.source.git_blob===s.pin.git_blob&&r.source_file===s.path);
  add("span "+r.qualified_name,!!s&&s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  add("bytes "+r.qualified_name,!!s&&H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
  add("assembly "+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])add(k+" pin "+r.qualified_name,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));
 }
 for(const r of reuse){const n=api.own.find(x=>x.name===r.name);add("helper exact "+r.name,!!n&&n.full===r.full&&n.full_pin.git_blob===r.full_pin.git_blob);}
 const subjects=api.whole_sources.filter(s=>s.path.startsWith("source/"));add("one new subject",subjects.length===1);
 const s=subjects[0],get=n=>api.own.find(r=>r.name===n);
 add("no admission",!/^\s*(sorry|admit|axiom)\b/m.test(s.source_text));
 add("no author evaluation directive",!/#eval|native_decide/.test(s.source_text));
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000","set_option maxRecDepth 10000"])add(option,s.source_text.includes(option));
 const prints=[...s.source_text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>({module:s.module,selector:"W20ScalarT240.Terminal5SixOneSixClosed."+m[1]}));
 add("three exact audits",prints.length===3&&JSON.stringify(prints)===JSON.stringify(api.prints));
 const local=get("actual_eleven_chain_excluded");
 for(const part of ["by_cases h5 : width=5","width_five_excluded","have hw6 : 6≤width","moving_cell width (base+8)","low_eight_five","high8 5","highCarryAt_eq","carry_one_lower","caps_phase9_512149_up_to_thirteen_excluded"])add("actual chain "+part,local.body.includes(part));
 add("genuine moving output index",local.body.includes("e8 g8 m8 4 i5"));
 add("prefix high carry cut4",local.type.includes("(scalarCarry (base+9)) 4=1"));
 add("width5 actual tail",get("width_five_excluded").body.includes("caps_scalar_tail 5 rows hc")&&get("width_five_excluded").body.includes("(3 : Nat)=14")&&get("width_five_excluded").body.includes("(3 : Nat)=2")&&get("width_five_excluded").body.includes("(3 : Nat)=8"));
 add("upper13 isolated",get("cell_upper").type.includes("x%10+(3+h)%10≤13"));
 add("lower9 isolated",get("carry_one_lower").type.includes("(hc : (p+h)/10=1) : 9≤p"));
 add("all five provider values",get("bounded_five_values").type.includes("p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13"));
 for(const name of ["caps_phase5_six_one_six_eleven_excluded","caps_phase5_71061_fifth_refined","caps_phase5_71066_fifth_nine"]){const r=get(name);add("same caps "+name,r.type.includes("(hc : capsB width rows=true)"));add("same allowed base "+name,r.type.includes("base=0 ∨ base=80 ∨ base=160"));add("width5 "+name,r.type.includes("(hw : 5≤width)"));}
 add("one output carry1",get("caps_phase5_71061_fifth_refined").type.includes("(scalarCarry (base+5)) 5=1"));
 add("six output carry0",get("caps_phase5_71066_fifth_nine").type.includes("(scalarCarry (base+5)) 5=0"));
 add("six output Q6fifth18",get("caps_phase5_71066_fifth_nine").type.includes("(base+6) []).getD 4 0=18"));
 add("six output Q7fifth12",get("caps_phase5_71066_fifth_nine").type.includes("(base+7) []).getD 4 0=12"));
 const reverse=JSON.parse(JSON.stringify(prior.current_api.value));reverse.called=reverse.called.filter(r=>r.qualified_name!=="W20ScalarT240.caps_head_data");reverse.whole_sources=reverse.whole_sources.filter(r=>!r.module.endsWith(".OuterHead"));reverse.counts=prior.old_api.value.counts;
 add("prior API full inverse",H.pin(JSON.stringify(reverse,null,2)+"\n").git_blob===prior.old_api.pin.git_blob);
 const ri=JSON.parse(JSON.stringify(prior.current_index.value));ri.api=prior.old_api.pin;ri.counts=prior.old_index.value.counts;ri.whole_sources=ri.whole_sources.filter(r=>!r.module.endsWith(".OuterHead"));
 add("prior index full inverse",H.pin(JSON.stringify(ri,null,2)+"\n").git_blob===prior.old_index.pin.git_blob);
 const rn=JSON.parse(rootNative["RECEIPT.json"].text);
 add("provider recorded PASS",rn.status==="PASS"&&rn.exit_code===0&&rn.original_invocations===1&&rn.axiom_prints===2);
 const provider=api.whole_sources.find(r=>r.module.endsWith(".Terminal9FourNineThirteenActual"));
 add("provider exact source",rn.source_git_blob===provider.pin.git_blob&&rn.source_sha256===provider.pin.sha256&&rn.source_bytes===provider.pin.bytes);
 add("provider stdout exact",H.pin(rootNative["STDOUT.txt"].text).sha256===rn.stdout_sha256);
 add("provider stderr exact",H.pin(rootNative["STDERR.txt"].text).sha256===rn.stderr_sha256);
 add("provider no rejected audit",!rootNative["STDOUT.txt"].text.includes("sorryAx")&&!rootNative["STDOUT.txt"].text.includes("error:"));
 return {schema:"phase5-six-one-six-closed-static-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",pass:checks.filter(c=>c.pass).length,fail:checks.filter(c=>!c.pass).length,checks,no_source_or_predicate_evaluation:true,no_native_invocation:true};
}
