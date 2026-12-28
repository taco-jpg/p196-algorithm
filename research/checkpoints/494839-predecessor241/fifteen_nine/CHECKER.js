function checkFifteenNine(input,H){
 const checks=[];const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});const eq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const {api,coreApi,core,actual,cone,prior,argument,repair}=input;
 for(const [label,a]of [["full",api],["core",coreApi]]){const wm=new Map(a.whole_sources.map(w=>[w.module,w]));for(const w of a.whole_sources)ck(label+"/source/"+w.module,eq(H.pin(w.source_text),w.pin));for(const group of ["own","called"])for(const r of a[group]){const id=label+"/"+group+"/"+(r.qualified_name??r.module+"."+r.name),w=wm.get(r.module);ck(id+"/whole",!!w);if(!w)continue;ck(id+"/source_pin",eq(r.source,w.pin));ck(id+"/path",r.source_file===w.path);ck(id+"/reconstruction",r.type+r.separator+r.body===r.full);ck(id+"/full_pin",eq(H.pin(r.full),r.full_pin));ck(id+"/type_pin",eq(H.pin(r.type),r.type_pin));ck(id+"/body_pin",eq(H.pin(r.body),r.body_pin));const sp=r.span,bs=sp.byte_start??sp.start_byte,be=sp.byte_end??sp.end_byte;ck(id+"/utf8_span",JSON.stringify(H.utf8(w.source_text).slice(bs,be))===JSON.stringify(H.utf8(r.full)));ck(id+"/valid_byte_range",Number.isInteger(bs)&&Number.isInteger(be)&&bs>=0&&be<=w.pin.bytes&&be>=bs);if(Number.isInteger(sp.char_start)&&Number.isInteger(sp.char_end))ck(id+"/char_span",w.source_text.slice(sp.char_start,sp.char_end)===r.full);else ck(id+"/byte_only_schema",Number.isInteger(bs)&&Number.isInteger(be));}}
 ck("full/counts",api.own.length===15&&api.called.length===48&&api.whole_sources.length===12&&api.prints.length===5);ck("core/counts",coreApi.own.length===11&&coreApi.called.length===39&&coreApi.whole_sources.length===4&&coreApi.prints.length===3);
 for(const s of [core,actual]){ck(s.module+"/pin",eq(H.pin(s.text),s.pin));ck(s.module+"/no_admission",!/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*(axiom|opaque)\s/m.test(s.text));ck(s.module+"/settings",s.text.includes("set_option autoImplicit false")&&s.text.includes("set_option Elab.async false")&&s.text.includes("set_option maxHeartbeats 8000000")&&s.text.includes("set_option maxRecDepth 10000"));for(const m of s.text.matchAll(/^#print axioms (.+)$/gm))ck(s.module+"/public_print/"+m[1],api.own.some(r=>r.module===s.module&&r.name===m[1]&&r.visibility==="public"));}
 const oldRows=new Map([...prior.own,...prior.called].map(r=>[r.qualified_name??r.module+"."+r.name,r]));for(const r of api.called){const o=oldRows.get(r.qualified_name??r.module+"."+r.name);ck("retained/"+(r.qualified_name??r.module+"."+r.name),!!o&&o.full===r.full&&eq(o.source,r.source));}
 const oldBalance=repair.own.find(r=>r.name==="thirteen_delayed_balance"),newBalance=api.own.find(r=>r.name==="thirteen_fourth_balance");ck("reused_private_balance/body",oldBalance.body===newBalance.body);ck("reused_private_balance/type",oldBalance.type.replace("thirteen_delayed_balance","thirteen_fourth_balance")===newBalance.type);
 const genericNames=["incoming_run_thirteen_fifteen_nine_seventh_upper","outgoing_run_fifth15_sixth9_false","runs_thirteen_fifteen_nine_false"];for(const n of genericNames){const r=api.own.find(x=>x.name===n);ck("run/"+n+"/no_context_omega",!/\bomega\b/.test(r.body));ck("run/"+n+"/same_A",r.full.includes("Run base width")&&r.full.includes("A"));}
 const literals=[
 "(hw : 8≤width)","(hw : 7≤width)","(hv3 : V.getD 3 0=7 ∨ V.getD 3 0=16)",
 "(ha3 : A.getD 3 0=13)","(ha4 : A.getD 4 0=15)","(ha5 : A.getD 5 0=9)",
 "have col7 : Terminal73WholeIncoming.Column (s 7) (s 8)",
 "(U.getD 7 0) (V.getD 7 0) (A.getD 6 0)",
 "have col6 : Terminal73WholeSuffix.Column (s 6) (s 7)",
 "have balance : (s 5).prevB+(s 5).loB=6+(s 5).hiB",
 "have upper : (s 7).prevB≤1",
 "(y=9 ∧ l=0 ∧ k=0) ∨ y=18",
 "h=1 ∧ b=0 ∧ k=0 ∧ c=3 ∧ l=0 ∧ w=1",
 "have hC6 : (s 6).hiC=1 := forced.2.2.2.2.2",
 "have lowB6 : (s 6).loB=0",
 "(hin : Terminal73WholeIncoming.Run base width U V A si)",
 "(hout : Terminal73WholeSuffix.Run base width A B C D so)",
 "have d4eq : D.getD 4 0=3+(so 5).hiC",
 "3 (D.getD 5 0) (Or.inl rfl) entry6",
 "exact cover.1 rfl",
 "rcases old with nine | rest"
 ];const text=core.text+"\n"+actual.text;literals.forEach((x,i)=>ck("semantic_binding/"+i,text.includes(x),x));
 const newCover=api.own.find(r=>r.name==="caps_third15_fifth15_sixth_six_cover");for(const n of [10,12,13,14,16,17])ck("actual_cover/"+n,newCover.type.includes("getD 5 0="+n));ck("actual_cover/no_nine",!newCover.type.includes("getD 5 0=9"));ck("actual_cover/width8",newCover.type.includes("8≤width"));ck("actual_cover/base",newCover.type.includes("base=0 ∨ base=80 ∨ base=160"));
 ck("cone/scope",cone.scope.new_subjects===1&&cone.scope.retained_original_imports===3&&cone.scope.total_modules===4&&cone.scope.subject_prints===3);ck("cone/new_subject",eq(cone.subject,core.pin));ck("cone/three_originals",cone.retained_original_metadata.selected.length===3);ck("cone/all_six_history",cone.retained_original_metadata.full.installed.length===6);const seen=new Set(["Std"]);for(const r of cone.dependency_order){ck("cone/topological/"+r.module,r.imports.every(m=>seen.has(m)));seen.add(r.module);}for(const r of cone.retained_original_metadata.selected){ck("cone/selected/"+r.module,cone.retained_original_metadata.full.installed.some(x=>JSON.stringify(x)===JSON.stringify(r)));ck("cone/restore_only/"+r.module,r.read_only===true&&r.object.bytes>0);}
 ck("argument/count",argument.findings.length===12);ck("argument/no_query",argument.new_numeric_or_physical_queries===0&&argument.native_invocations===0);ck("argument/width8",argument.incoming_window.minimum_width===8&&argument.outgoing_window.minimum_width===7);ck("status/source_only",api.status==="SOURCE_ONLY_NOT_INVOKED"&&coreApi.status==="SOURCE_ONLY_NOT_INVOKED"&&cone.status==="PREPARATION_ONLY_NOT_INVOKED");
 return{schema:"P196_FIFTEEN_SIXTH_NINE_STATIC_COMPARISON_V1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,records:checks,counts:api.counts,native_or_predicate_or_query_invocations:0};
}
