function checkFifteenThirteenSeventh(input,H){
 const checks=[];const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});const eq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const {api,coreApi,core,actual,cone,prior,argument,history,sourceIndex}=input;
 for(const [label,a]of [["full",api],["core",coreApi]]){const wm=new Map(a.whole_sources.map(w=>[w.module,w]));for(const w of a.whole_sources)ck(label+"/source/"+w.module,eq(H.pin(w.source_text),w.pin));for(const group of ["own","called"])for(const r of a[group]){const id=label+"/"+group+"/"+(r.qualified_name??r.module+"."+r.name),w=wm.get(r.module);ck(id+"/whole",!!w);if(!w)continue;ck(id+"/source_pin",eq(r.source,w.pin));ck(id+"/path",r.source_file===w.path);ck(id+"/reconstruction",r.type+r.separator+r.body===r.full);ck(id+"/full_pin",eq(H.pin(r.full),r.full_pin));ck(id+"/type_pin",eq(H.pin(r.type),r.type_pin));ck(id+"/body_pin",eq(H.pin(r.body),r.body_pin));const sp=r.span,bs=sp.byte_start??sp.start_byte,be=sp.byte_end??sp.end_byte;ck(id+"/utf8_span",JSON.stringify(H.utf8(w.source_text).slice(bs,be))===JSON.stringify(H.utf8(r.full)));ck(id+"/valid_byte_range",Number.isInteger(bs)&&Number.isInteger(be)&&bs>=0&&be<=w.pin.bytes&&be>=bs);if(Number.isInteger(sp.char_start)&&Number.isInteger(sp.char_end))ck(id+"/char_span",w.source_text.slice(sp.char_start,sp.char_end)===r.full);else ck(id+"/byte_only_schema",Number.isInteger(bs)&&Number.isInteger(be));}}
 ck("full/counts",api.own.length===11&&api.called.length===46&&api.whole_sources.length===11&&api.prints.length===6);ck("core/counts",coreApi.own.length===8&&coreApi.called.length===39&&coreApi.whole_sources.length===4&&coreApi.prints.length===4);
 for(const s of [core,actual]){ck(s.module+"/pin",eq(H.pin(s.text),s.pin));ck(s.module+"/no_admission",!/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*(axiom|opaque)\s/m.test(s.text));ck(s.module+"/settings",s.text.includes("set_option autoImplicit false")&&s.text.includes("set_option Elab.async false")&&s.text.includes("set_option maxHeartbeats 8000000")&&s.text.includes("set_option maxRecDepth 10000"));for(const m of s.text.matchAll(/^#print axioms (.+)$/gm))ck(s.module+"/public_print/"+m[1],api.own.some(r=>r.module===s.module&&r.name===m[1]&&r.visibility==="public"));}
 const oldRows=new Map([...prior.own,...prior.called].map(r=>[r.qualified_name??r.module+"."+r.name,r]));for(const r of api.called){const o=oldRows.get(r.qualified_name??r.module+"."+r.name);ck("retained/"+(r.qualified_name??r.module+"."+r.name),!!o&&o.full===r.full&&eq(o.source,r.source));}
 const own=n=>api.own.find(r=>r.name===n),both=core.text+"\n"+actual.text;
 const literals=[
 "(hw : 8≤width)","(hw : 7≤width)","(hin : Terminal73WholeIncoming.Run base width U V A si)","(hout : Terminal73WholeSuffix.Run base width A B C D so)",
 "have col5 : Terminal73WholeIncoming.Column (s 5) (s 6)","have col6 : Terminal73WholeIncoming.Column (s 6) (s 7)","have col7 : Terminal73WholeIncoming.Column (s 7) (s 8)",
 "(U.getD 7 0) (V.getD 7 0) (A.getD 6 0)","v5b bd5.2.2.1 bd5.2.2.2.2.2.2 bd6.2.2.2.1","v6b bd7.2.2.2.1 e15 hv6 e13",
 "have col4 : Terminal73WholeSuffix.Column (s 4) (s 5)","have col5 : Terminal73WholeSuffix.Column (s 5) (s 6)","have col6 : Terminal73WholeSuffix.Column (s 6) (s 7)",
 "have lowA5 : (s 5).loA=1","have lowB5 : (s 5).loB=1","have lowC5 : (s 5).loC=1","have lowA6 : (s 6).loA=1","have lowB6 : (s 6).loB=0","have lowC6 : (s 6).loC=1",
 "h=0 ∧ b=7 ∧ k=0 ∧ c=10 ∧ l=1 ∧ w=0 ∧ d=1","(a=4 ∧ h=1 ∧ b=10 ∧ j=1 ∧ c=8 ∧ d=17+w)","(a=5 ∧ h=0 ∧ b=11 ∧ j=1 ∧ c=9 ∧ w=0 ∧ d=9)",
 "let U := rows.getD (base+71) []","let V := rows.getD (base+72) []","let A := rows.getD (base+73) []","let B := rows.getD (base+74) []","let C := rows.getD (base+75) []","let D := rows.getD (base+76) []",
 "Terminal73WholeIncoming.caps_run width rows hc base hb","Terminal73WholeSuffix.caps_run width rows hc base hb",
 "have d4 : D.getD 4 0=3+(so 5).hiC := profile.2.2.2.2","have cb : (so 5).hiC≤1 := bound5.2.2.2.2.2.1","have entry4 : D.take 4=[1,2,0,4] := one.2.2.2.2.2",
 "width rows hc base hb (by omega) (D.getD 4 0) (D.getD 5 0) dc entry6","exact late.2 (by omega)","base width U V A B C D si so hin hout hw hf hs b4 c4 conditional",
 "D.take 6=[1,2,0,4,4,1]","highCarryAt A (scalarCarry (base+73)) 7=1","highCarryAt A (scalarCarry (base+73)) 7=0",
 "D.take 7=[1,2,0,4,4,1,17]","D.take 7=[1,2,0,4,4,1,18]","D.take 7=[1,2,0,4,4,1,9]"
 ];
 literals.forEach((t,i)=>ck("semantic-binding/"+i,both.includes(t),t));
 ck("incoming-lower/minimal",!own("fifteen_thirteen_delayed_lower").type.includes("Run")&&own("fifteen_thirteen_delayed_lower").type.includes("3≤(g+j)%10"));
 ck("actual-final/width8",own("caps_third15_fifth15_sixth13_seventh_cover").type.includes("(hw : 8≤width)"));
 ck("actual-final/same-base",own("caps_third15_fifth15_sixth13_seventh_cover").type.includes("base=0 ∨ base=80 ∨ base=160"));
 ck("generic-join/no-new-omega",!/\bomega\b/.test(own("runs_fifteen_thirteen_seventh_profile").body.replace("(by omega)","")));
 ck("no-unsupported-by-contra",!/\bby_contra\b/.test(both));
 const caller=api.called.find(r=>r.name==="caps_phase76_1204_three_four_sixth_cover");
 ck("late/exact-pin",caller.source.git_blob==="cc499f38a8711a6da451a3efbb545614a1786273");ck("late/exact-entry",caller.type.includes("(hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,d,w])"));
 ck("history/old-pin",eq(H.pin(history.old.text),history.old.pin));ck("history/current-pin",eq(history.current,core.pin));
 const c=history.change;ck("history/old-segment",history.old.text.slice(c.start_char,c.start_char+c.old_text.length)===c.old_text);
 ck("history/forward",history.old.text.slice(0,c.start_char)+c.new_text+history.old.text.slice(c.start_char+c.old_text.length)===core.text);
 ck("history/reverse",core.text.slice(0,c.start_char)+c.old_text+core.text.slice(c.start_char+c.new_text.length)===history.old.text);
 ck("history/uninvoked",history.status==="UNINVOKED_DRAFT_TO_UNINVOKED_FROZEN_SOURCE");
 ck("cone/scope",cone.scope.new_subjects===1&&cone.scope.retained_original_imports===3&&cone.scope.total_modules===4&&cone.scope.subject_prints===4);
 ck("cone/subject",eq(cone.subject,core.pin));ck("cone/three-originals",cone.retained_original_metadata.selected.length===3);ck("cone/full-six-history",cone.retained_original_metadata.full.installed.length===6);
 const seen=new Set(["Std"]);for(const r of cone.dependency_order){ck("cone/topological/"+r.module,r.imports.every(m=>seen.has(m)));seen.add(r.module);}
 for(const r of cone.retained_original_metadata.selected){ck("cone/row/"+r.module,cone.retained_original_metadata.full.installed.some(x=>JSON.stringify(x)===JSON.stringify(r)));ck("cone/restore-only/"+r.module,r.read_only===true&&r.object.bytes>0);}
 for(const r of sourceIndex.sources){const w=api.whole_sources.find(w=>w.module===r.module);ck("index/source/"+r.module,!!w&&eq(r.pin,w.pin));ck("index/imports/"+r.module,JSON.stringify(r.imports)===JSON.stringify([...w.source_text.matchAll(/^import (.+)$/gm)].map(m=>m[1])));}
 ck("argument/ten-findings",argument.findings.length===10);ck("argument/source-only",argument.status==="SOURCE_ONLY_NOT_INVOKED");ck("status/no-native-upgrade",api.status==="SOURCE_ONLY_NOT_INVOKED"&&coreApi.status==="SOURCE_ONLY_NOT_INVOKED"&&cone.status==="PREPARATION_ONLY_NOT_INVOKED");
 return {schema:"P196_FIFTEEN_THIRTEEN_SEVENTH_AUTHOR_COMPARISON_V1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,records:checks,counts:api.counts,native_or_predicate_or_query_invocations:0};
}