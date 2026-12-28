function checkRawNoNinePeer(I,U,D){
const checks=[];const add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
const rec=s=>U.rawIdentity(U.utf8Encode(s));const id=r=>[r.bytes,r.sha256,r.computed_git_blob||r.git_blob].join("/");const same=(a,b)=>id(a)===id(b);
const get=k=>{if(!I.pool[k]||typeof I.pool[k].body!=="string")throw Error("Missing "+k);return I.pool[k].body;};
for(const [sha,v]of Object.entries(I.pool)){const x=rec(v.body);add("Whole body "+sha,x.computed_git_blob===sha&&same(x,v.record));}
const A=JSON.parse(get(I.refs.author_index)),M=JSON.parse(get(I.refs.map)),V=JSON.parse(get(I.refs.inverse)),S=get(I.refs.source),T=get(I.refs.audit),P=get(I.refs.parent_source);
const n=D(S,I.endpoint),p=D(P,I.parent_endpoint),a=D(T.replace(/^example\b/m,"theorem imported_example"),"imported_example");
add("Original60 header exact",n.header===p.header&&n.args.length===60&&JSON.stringify(n.args)===JSON.stringify(p.args));
add("Entire parent first conjunct exact",n.result==="("+p.result+") ∧\n    q (i+4)≠9");
add("Whole imported audit same type",a.type===n.type&&a.args.length===60);
add("Single unchanged60 parent application",n.proof.split(I.parent_module+"."+I.parent_endpoint).length===2&&M.exact_parent_operand_block.trim().split(/\s+/).join(" ")===p.args.join(" ")&&n.proof.includes(M.exact_parent_operand_block));
add("Imported audit application all60",a.proof.trim().replace(/\s+/g," ")==="exact "+I.module+"."+I.endpoint+" "+n.args.join(" "));
add("Map exact header/result/proof",M.literal_header===n.header&&M.complete_result===n.result&&M.complete_public_proof.trim()===n.proof);
add("No new caller hypothesis",JSON.stringify(M.new_assumptions)==="[]"&&!n.header.includes("i+5<L")&&!n.header.includes("hGuardH")&&!n.header.includes("d (i+4)=15"));
add("Imports and axiom queries exact",S.startsWith("import "+I.parent_module+"\n")&&T.startsWith("import "+I.module+"\n")&&S.includes("#print axioms "+I.endpoint)&&T.includes("#print axioms "+I.module+"."+I.endpoint));
add("No placeholder or new axiom",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(S+T));
add("Public proof uses no solver",!/\b(omega|aesop|decide_all|unfold|native_decide)\b/.test(n.proof));
for(const c of M.copied_declarations){const donor=get(c.donor.computed_git_blob||c.donor.git_blob);add("Literal inherited "+c.name,S.includes(c.body)&&donor.includes(c.body));}
for(const h of M.new_scalar_helpers){const d=D(S,h.name);add("New helper exact "+h.name,S.includes(h.body)&&same(rec(h.body),h.record));add("Helper arity bound "+h.name,h.nat_value_arguments<=3&&h.nat_names.length===h.nat_value_arguments&&!d.header.includes("Nat → Nat"));}
add("All private declarations accounted",M.copied_declarations.length===11&&M.new_scalar_helpers.length===15&&(S.match(/^private (?:def|theorem) /gm)||[]).length===26);
add("Creation inverse counts",V.pair_count===2&&V.stage_count===2&&V.position_count===2&&V.pairs.length===2&&V.stages.length===2);
for(let j=0;j<V.pairs.length;j++){const p=V.pairs[j],st=V.stages.filter(x=>x.pair===j);let b=V.pool[p.before.computed_git_blob].body;const original=b;let ok=same(rec(b),p.before);for(const x of st){ok=ok&&b.slice(x.start_utf16,x.start_utf16+x.before_text.length)===x.before_text&&same(rec(b),x.before_record);b=b.slice(0,x.start_utf16)+x.after_text+b.slice(x.start_utf16+x.before_text.length);ok=ok&&same(rec(b),x.after_record);}const final=b;ok=ok&&b===V.pool[p.after.computed_git_blob].body&&same(rec(b),p.after);for(const x of [...st].reverse()){ok=ok&&b.slice(x.start_utf16,x.start_utf16+x.after_text.length)===x.after_text;b=b.slice(0,x.start_utf16)+x.before_text+b.slice(x.start_utf16+x.after_text.length);}add("Complete bidirectional creation pair"+j,ok&&b===original&&final===(j===0?S:T));}
add("Selected source unchanged through author correction",same(A.selected.source,rec(S))&&same(A.selected.audit,rec(T))&&A.source_comparisons.selected_source_changes===0&&A.source_comparisons.full_checker_rerun===false);
const first=JSON.parse(get(I.refs.author_first_checks)),focused=JSON.parse(get(I.refs.author_focused_checks));
add("Original failure history preserved",first.check_count===226&&first.failed.length===9&&first.observations.filter(x=>x.pass).length===217);
add("Only focused metadata resolution adopted",focused.focused_check_count===23&&focused.effective_source_check_count===226&&focused.focused_observations.every(x=>x.pass)&&focused.effective_source_observations.every(x=>x.pass)&&focused.full_checker_replayed===false);
for(const t of I.manual_topics)add("Manual source inlets "+t.topic,t.anchors.every(x=>S.includes(x)),t.finding);
return {schema:"p196-root179-raw-q14-no-nine-independent-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL_SOURCE_REVIEW",checks,count:checks.length,failures:checks.filter(x=>!x.pass),selected:{source:rec(S),audit:rec(T)},full_arity:60,whole_parent_retained:true,helper_count:15,copied_declarations:11,manual_topics:I.manual_topics.length,operations:{native:0,parent_checker:0,author_checker:0,finite_search:0,source_edits:0},qualification:"Structural and symbolic source review only; no Lean elaboration or kernel admission is asserted."};
}
