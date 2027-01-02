function checkNormalizedCommentSuccessor(d,H){
 const checks=[],eq=H.equal,must=(v,label)=>{checks.push({label,matched:!!v});if(!v)throw Error(label);};
 for(const [k,w]of Object.entries(d))must(eq(H.textPin(w.raw),w.pin),"Whole immutable "+k);
 const old=d.old_source.raw,now=d.source.raw,a=d.old_API.data,b=d.API.data,inv=d.inverse.data,ai=d.API_inverse.data;
 must(old.replace("carry trace admit the same","carry trace use the same")===now,"Exactly one ordinary comment word; every other source byte literal");
 must(inv.full_before_utf8===old&&inv.full_after_utf8===now&&eq(inv.before,d.old_source.pin)&&eq(inv.after,d.source.pin)&&inv.regions.length===1,"Whole source inverse endpoints and sole region");
 const e=inv.regions[0];must(old.slice(0,e.before_start_utf16)+e.after+old.slice(e.before_start_utf16+e.before.length)===now&&now.slice(0,e.after_start_utf16)+e.before+now.slice(e.after_start_utf16+e.after.length)===old,"Whole exact forward and reverse comment inverse");
 must(ai.full_before_utf8===d.old_API.raw&&ai.full_after_utf8===d.API.raw&&eq(ai.before,d.old_API.pin)&&eq(ai.after,d.API.pin),"Complete exact API metadata inverse");
 must(!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(now)&&!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(d.driver.raw),"Unchanged literal raw token gate now passes");
 const sub=JSON.parse(JSON.stringify(a.subject));sub.source=d.source.pin;sub.full_source_utf8=now;
 must(eq(sub,b.subject)&&b.subject.full_driver_utf8===d.driver.raw&&eq(b.subject.driver,d.driver.pin),"Only exact source identity/text changes in complete API subject");
 must(a.own_declarations.length===8&&b.own_declarations.length===8,"All eight declarations retained");
 const loc=["source","source_start_utf16","source_end_utf16","source_start_byte","source_end_byte"];
 for(let i=0;i<8;i++){
  const x=a.own_declarations[i],y=b.own_declarations[i];
  for(const k of Object.keys(x).filter(k=>!loc.includes(k)))must(eq(x[k],y[k]),"Literal declaration "+i+" "+k);
  must(eq(y.source,d.source.pin)&&now.slice(y.source_start_utf16,y.source_end_utf16)===x.full_declaration&&old.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration,"Exact complete unchanged declaration spans "+i);
  must(y.source_start_byte===H.textPin(now.slice(0,y.source_start_utf16)).bytes&&y.source_end_byte===H.textPin(now.slice(0,y.source_end_utf16)).bytes,"Exact current UTF8 declaration offsets "+i);
 }
 must(a.public_types.length===3&&b.public_types.length===3,"All three complete public types");
 for(let i=0;i<3;i++){
  const x=a.public_types[i],y=b.public_types[i];
  for(const k of Object.keys(x).filter(k=>!loc.includes(k)))must(eq(x[k],y[k]),"Literal public type/example "+i+" "+k);
  must(eq(y.source,d.source.pin)&&now.slice(y.source_start_utf16,y.source_end_utf16)===old.slice(x.source_start_utf16,x.source_end_utf16),"Literal full declaration interval for public type "+i);
 }
 for(const k of ["schema","status","complete_public_type_driver","ordered_axiom_audits","source_axiom_commands","direct_defining_contracts","standard_library_contracts","current_authority","parents","driver_inverse","mathematical_scope","proof_interfaces","open_obligations","native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations","findings","repair_history"])must(eq(a[k],b[k]),"Unchanged complete imported contract or scope "+k);
 const counts={...a.counts,source_bytes:d.source.pin.bytes};must(eq(counts,b.counts),"Only two source bytes removed; type/audit counts unchanged");
 const oc=d.old_closure.data,nc=d.closure.data,own=b.subject.module;
 must(eq(oc.nodes.filter(n=>n.module!==own),nc.nodes.filter(n=>n.module!==own)),"All complete supplier rows literal");
 for(const k of ["root","current_authority","edges","standard_edges","topological_order","counts","execution"])must(eq(oc[k],nc[k]),"Literal dependency cone "+k);
 const on=oc.nodes.find(n=>n.module===own),nn=nc.nodes.find(n=>n.module===own),en={...on,source:d.source.pin,full_source_utf8:now};must(eq(en,nn),"Only exact own source identity/text changes in closure");
 must(eq(b.dependency_closure.document,d.closure.pin)&&eq(d.prior_peer.data.subject.source,d.old_source.pin)&&eq(d.prior_peer.data.subject.driver,d.driver.pin)&&eq(d.prior_peer.data.subject.API,d.old_API.pin),"Current closure and inherited whole-review subjects joined");
 must(!d.current.data.excluded_source_ids.includes(d.source.pin.git_blob)&&!d.current.data.excluded_source_ids.includes(d.old_source.pin.git_blob),"Both old and fresh Normalized sources remain unentered");
 must(eq(d.current_qualification.data.subjects.find(x=>x.module===own)?.source,d.old_source.pin)||d.current_qualification.data.subjects===undefined,"Retained current173 qualification explicitly historical");
 return{schema:"P196_NORMALIZED_CARRY_COMMENT_SUCCESSOR_CHECKS_V1",status:"CLOSED_COMMENT_ONLY_SOURCE_TYPE_API_JOIN_NATIVE_PENDING",comparisons:checks.length,checks,findings:[],declarations:8,full_types:3,ordered_audits:3,source_or_proof_execution:0};
}
