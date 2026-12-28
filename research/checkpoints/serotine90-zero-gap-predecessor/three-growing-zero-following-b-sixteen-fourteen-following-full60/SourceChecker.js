function checkQ14DH14Following60Source(I,U){
 const checks=[];const req=(pass,label,detail=null)=>checks.push({pass:!!pass,label,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.trim().replace(/\s+/g," ");
 for(const [sha,row] of Object.entries(I.pool)){
  const got=U.rawIdentity(U.utf8Encode(row.body));req(eq(got,row.record)&&got.computed_git_blob===sha,"whole:"+sha,got);
 }
 const body=r=>I.pool[I.roles[r]].body;
 const read=Function(body("declaration_parser")+";return declaration;")();
 const s=body("source"),a=body("audit"),p=read(body("parent_source"),I.parent_endpoint),d=read(s,I.endpoint);
 const map=JSON.parse(body("operand_map"));
 req(d.header===p.header,"original60_header");
 req(d.args.length===60&&eq(d.args,p.args),"original60_arguments");
 req(d.result==="("+p.result+") ∧\n  ("+I.added_result+")","whole_parent_and_new_consequence");
 req(map.frame_header===p.header&&eq(map.frame_operands,p.args),"operand_map_literal");
 req(s.startsWith("import "+I.parent_module+"\n"),"source_import");
 req(a.startsWith("import "+I.module+"\n"),"audit_import");
 req((s.match(/^theorem /gm)||[]).length===1,"one_public");
 req(!/\b(?:sorry|admit|axiom|unsafe)\b/.test(s.replace(/\/\*![\s\S]*?\*\//g,"").replace(/^#print axioms .*$/gm,"")),"no_new_axiom_or_hole");
 req(!/\b(?:omega|unfold|simp_all|aesop)\b/.test(d.proof),"public_solver_zero");
 req(!/hGuardH|hDH/.test(d.header),"inlets_returned_only");
 req(d.proof.includes("refine ⟨hWhole, ?_⟩\n  intro hDH"),"parent_then_DH");
 req(d.proof.includes("intro hGuardH"),"guard_conditional");
 req(!/hFA \(i\+5\)/.test(d.proof),"no_F_map_at_K");
 const fq=I.parent_module+"."+I.parent_endpoint;
 req(norm(d.proof.slice(d.proof.indexOf(fq)+fq.length,d.proof.indexOf("refine ⟨hWhole")))===p.args.join(" "),"whole_parent_call");
 req((d.proof.match(new RegExp(I.parent_endpoint,"g"))||[]).length===1,"one_parent_call");
 function literal(src,n){
  const m=new RegExp("^(?:private )?(?:def|theorem) "+n+"\\b","m").exec(src);if(!m)throw Error(n);
  const t=src.slice(m.index+m[0].length),next=/^(?:private )?(?:def|theorem) \w+/m.exec(t);
  return src.slice(m.index,next?m.index+m[0].length+next.index:src.length).trim()+"\n";
 }
 for(const n of I.copied_declarations)req(literal(s,n)===literal(body("parent_source"),n),"copy:"+n);
 req(I.copied_declarations.length===15,"copy_count15");
 const ns=[...s.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]).filter(n=>!I.copied_declarations.includes(n));
 req(ns.length===43&&eq(ns,I.manual_helpers.map(x=>x.name)),"new_helpers43");
 for(const x of I.manual_helpers){
  const h=read(s,x.name),count=[...h.header.matchAll(/\(([^():]+)\s*:\s*Nat\)/g)].reduce((n,m)=>n+m[1].trim().split(/\s+/).length,0);
  req(h.header===x.header&&h.result===x.conclusion&&h.proof===x.proof,"manual_literal:"+x.name);
  req(count>=1&&count<=4,"nat_width:"+x.name,count);
  req(x.manual_argument.length>30,"manual_argument:"+x.name);
 }
 const audits=a.split(/^example /m).slice(1).map((x,k)=>read("theorem Audit"+k+" "+x,"Audit"+k));
 req(audits.length===3,"three_audits");
 req(audits[0].header===d.header&&audits[0].result===d.result,"audit60_type");
 req(audits[1].header===d.header+"\n    (hDH : d (i+4)=14)","audit61_header");
 req(audits[1].result==="("+I.common_result+") ∧\n    ("+I.guard+" →\n      "+I.profiles+")","audit61_result");
 req(audits[2].header===d.header+"\n    (hDH : d (i+4)=14)\n    (hGuardH : "+I.guard+")","audit62_header");
 req(audits[2].result===I.profiles,"audit62_result");
 req(eq(audits.map(x=>x.args.length),[60,61,62]),"audit_arities");
 const call=I.module+"."+I.endpoint+" "+d.args.join(" ");
 req(norm(audits[0].proof)==="exact "+call,"audit60_call");
 req(norm(audits[1].proof)==="exact ("+call+").2 hDH","audit61_call");
 req(norm(audits[2].proof)==="exact (("+call+").2 hDH).2 hGuardH","audit62_call");
 const query="#print axioms "+I.module+"."+I.endpoint;
 req(s.trim().endsWith(query)&&a.trim().endsWith(query),"axiom_queries");
 const id=read(s,"following_indices");
 req(id.result.startsWith("i+5≤L ∧")&&!id.result.includes("i+5<L ∧"),"no_strict_K_room");
 req(literal(s,"growing_balance").includes("q i + q (i - 1) + carry q i + backCarry q L i"),"current_low_growing");
 for(const [q,w,r] of [["a","L+1","hAKR"],["e","L+2","hEKR"],["d","L+3","hDKR"],["u","L+3","hDKR"],["r","L+3","hDKR"],["q","L+3","hDKR"]])
  req(d.proof.includes("column_constraints "+q+" ("+w+") (i+5) h"+q+" "+r),"width:"+q);
 for(const [n,f] of Object.entries(I.required_public_fragments))req(d.proof.includes(f),"join:"+n);
 const inv=JSON.parse(body("inverse"));
 req(inv.pair_count===2&&inv.stage_count===2&&inv.position_count===2,"inverse_counts");
 for(let k=0;k<2;k++){
  const p=inv.pairs[k],t=inv.stages[k],b=inv.pool[p.before.computed_git_blob].body;
  const f=b.slice(0,t.start_utf16)+t.after_text+b.slice(t.start_utf16+t.before_text.length);
  req(eq(U.rawIdentity(U.utf8Encode(b)),p.before),"inverse_before:"+k);
  req(eq(U.rawIdentity(U.utf8Encode(f)),p.after),"inverse_forward:"+k);
  req(f.slice(0,t.start_utf16)+t.before_text+f.slice(t.start_utf16+t.after_text.length)===b,"inverse_reverse:"+k);
  req(f===body(k===0?"source":"audit"),"inverse_selected:"+k);
 }
 req(inv.dependency_edits.length===0,"no_dependency_edits");
 req(I.manual_topics.length===15,"manual_topics15");
 req(I.current_execution===null&&I.native_result===null&&I.observed_axioms===null,"native_unbound");
 req(Object.values(I.prohibited_invocations).every(v=>v===0),"no_prohibited_invocation");
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-q14-dh14-following60-source-checks-v1",status:failed.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON_ONLY_UNCOMPILED",checks,failed,check_count:checks.length,selected:{source:I.pool[I.roles.source].record,audit:I.pool[I.roles.audit].record},native:null};
}
