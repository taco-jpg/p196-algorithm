function checkSourcePacket(input,hash,parser){
 const checks=[];const check=(name,ok)=>checks.push({name,pass:!!ok});
 const compact=s=>s.replace(/∀\s+i\s*:\s*Nat\s*,/g,"∀ i,").replace(/\s+/g,"");
 const gitOf=x=>(x.git_blob&&x.git_blob_sha1&&x.git_blob!==x.git_blob_sha1)?null:(x.git_blob||x.git_blob_sha1);
 const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&!!gitOf(a)&&gitOf(a)===gitOf(b);
 function splitTop(s){let d=0,a=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]==="∧"&&!d){out.push(s.slice(a,i).trim());a=i+1;}}if(d)throw Error("Unbalanced field");out.push(s.slice(a).trim());return out.filter(Boolean);}
 function historyFields(raw,selected){const c=raw.slice(raw.indexOf(" :\n")+4).trim(),v=c.indexOf("∃ V : Nat,"),top=c.slice(0,c.indexOf("∃ r")).replace(/∧\s*$/,"").trim(),body=c.slice(v+"∃ V : Nat,".length).trim();if(!selected)return[top,...splitTop(body)];const a=body.indexOf("∃ a c h : Nat,");return[top,...splitTop(body.slice(0,a)),...splitTop(body.slice(a+"∃ a c h : Nat,".length))];}
 function genericFields(raw){const c=raw.slice(raw.indexOf(" :\n")+4).trim(),a=c.indexOf("∃ a c h : Nat,");return [...splitTop(c.slice(0,a)),...splitTop(c.slice(a+"∃ a c h : Nat,".length))];}
 function instantiate(s){return s.replace(/\b(v|q|Q)\b/g,x=>({v:"(columnSum v V)",q:"(columnSum q W)",Q:"W"}[x])).replace(/([\[,=]\s*)\(columnSum ([vq]) ([VW])\)\s+([0-9]+|i)\b/g,"$1columnSum $2 $3 $4");}
 function listParts(s){const m=s.match(/^\[([\s\S]*)\]\s*=\s*\[([\s\S]*)\]$/);if(!m)throw Error("Expected literal list equality");return[m[1].split(",").map(compact),m[2].split(",").map(compact)];}
 const ds=parser.declarations(input.source),d=ds.find(x=>x.name===input.endpoint),es=parser.auditExamples(input.audit),fq=input.module+"."+input.endpoint;
 check("source full pin",pinEq(hash(input.source),input.pins.source));
 check("audit full pin",pinEq(hash(input.audit),input.pins.audit));
 check("single public declaration without private copies",ds.length===1&&!!d&&!d.private&&d.kind==="theorem");
 if(!d)throw Error("Missing public theorem");
 const raw=d.raw_type,args=parser.explicitArguments(raw),hp=input.history_provider,sp=input.selected_provider;
 check("raw public/audit equality",es.length===1&&es[0].raw_type===raw);
 check("raw type pin",pinEq(hash(raw),input.pins.raw_type));
 check("trimmed type pin",pinEq(hash(raw.trim()),input.pins.trimmed_type));
 check("same nine callers",JSON.stringify(args)===JSON.stringify(["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 check("source/audit origins paired",input.api.source.commit===input.api.audit.commit&&/^[0-9a-f]{40}$/.test(input.api.source.commit));
 check("source metadata/hash aliases",pinEq(input.api.source,input.pins.source)&&input.api.source.git_blob_sha1===input.pins.source.git_blob);
 check("audit metadata/hash aliases",pinEq(input.api.audit,input.pins.audit)&&input.api.audit.git_blob_sha1===input.pins.audit.git_blob);
 for(const name of ["full_public_types","full_expanded_types"])check(name,input.api[name][fq]===raw.trim());
 for(const name of ["raw_public_types","raw_expanded_types"])check(name,input.api[name][fq]===raw);
 check("API caller count",input.api.explicit_argument_counts[fq]===9);
 check("API caller order",JSON.stringify(input.api.argument_order[fq])===JSON.stringify(args));
 const imports=[...input.source.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
 check("only two direct public providers",JSON.stringify(imports)===JSON.stringify([hp.module,sp.module]));
 check("API direct imports",JSON.stringify(imports)===JSON.stringify(input.api.direct_imports));
 for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("strict option "+o,input.source.includes("set_option "+o)&&input.audit.includes("set_option "+o));
 check("source namespace/axiom print",input.source.includes("#print axioms "+input.endpoint+"\n\nend "+input.module));
 check("audit FQN axiom print",input.audit.includes("#print axioms "+fq));
 check("literal audit complete direct call",es.length===1&&es[0].body.trim()==="by\n  exact "+fq+" "+args.join(" "));
 check("no unsupported placeholder or substitution",!/\b(sorry|admit|axiom|native_decide|by_contra|subst)\b/.test(input.source));
 check("no new predecessor selection or provider proof rerun",!/\b(canonical_exists|actual_predecessor|representation_next|same_canonical_columns|ng_cell|growing_emission)\b/.test(d.body));
 check("source assembly exact",input.assembly.segments.map(x=>x.text).join("")===input.source);
 check("audit assembly exact",input.assembly.audit_text===input.audit);
 for(const [name,provider] of [["history",hp],["selected",sp]]){
  const pd=parser.declarations(provider.source).find(x=>x.name===provider.endpoint),pa=parser.auditExamples(provider.audit);
  check(name+" provider source exact",pinEq(hash(provider.source),provider.source_pin));
  check(name+" provider audit exact",pinEq(hash(provider.audit),provider.audit_pin));
  check(name+" provider public raw type exact",!!pd&&pd.raw_type===provider.raw_type);
  check(name+" provider literal audit exact",pa.some(x=>x.raw_type===provider.raw_type));
  check(name+" provider caller order exact",JSON.stringify(parser.explicitArguments(provider.raw_type))===JSON.stringify(provider.caller_order));
  check(name+" provider full proof not copied",!!pd&&!input.source.includes(pd.body.trim()));
  check(name+" direct application occurs once",input.source.split(provider.module+"."+provider.endpoint).length-1===1);
  check(name+" provider native pending retained",provider.native_acceptance===false);
 }
 check("history review gap explicit",hp.genuine_review===null&&hp.documentation_status.includes("unfinished"));
 const sr=sp.genuine_review,review=JSON.parse(sr.text),sfq=sp.module+"."+sp.endpoint;
 check("selected current genuine review complete hash",pinEq(hash(sr.text),sr));
 check("selected genuine review current schema/status",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0);
 check("selected genuine review exact source pair",review.reviewed_commit===sp.commit&&review.source.commit===sp.commit&&review.audit.commit===sp.commit);
 check("selected genuine review exact source/audit pins",pinEq(review.source,sp.source_pin)&&pinEq(review.audit,sp.audit_pin));
 check("selected genuine review exact raw type",review.raw_public_types[sfq]===sp.raw_type);
 check("selected genuine review exact full type",review.full_public_types[sfq]===sp.raw_type.trim());
 check("selected genuine review native pending",review.native_acceptance===false);
 const prefix=s=>s.slice(0,s.indexOf(" :\n"));
 check("whole nine-caller hypothesis prefix unchanged",prefix(raw)===prefix(hp.raw_type));
 check("same k>=3 and W>=5 input guards",prefix(raw).includes("(hk : 3 ≤ k)")&&prefix(raw).includes("(hW : 5 ≤ W)"));
 check("no new history premise in inputs",parser.explicitArguments(raw).length===9&&!prefix(raw).includes("Admissible")&&!prefix(raw).includes("nextColumns"));
 const old=historyFields(hp.raw_type,false),now=historyFields(raw,true),generic=genericFields(sp.raw_type);
 check("all twenty-six original history predicates mapped",old.length===26&&input.history_field_transport.length===26);
 check("all thirty-four current predicates mapped",now.length===34&&JSON.stringify(now)===JSON.stringify(input.output_fields));
 for(const f of input.history_field_transport){
  check("history map old "+f.id,compact(old[f.old_index-1])===compact(f.old_expression));
  check("history map new "+f.id,compact(now[f.new_index-1])===compact(f.new_expression));
  if(f.operation==="unchanged")check("history unchanged "+f.id,compact(f.old_expression)===compact(f.new_expression));
  else if(f.operation==="strengthen derived lower bound")check("history strengthens only "+f.id,(compact(f.old_expression)==="6≤W"&&compact(f.new_expression)==="7≤W")||(compact(f.old_expression)==="5≤V"&&compact(f.new_expression)==="6≤V"));
  else{
   const a=listParts(f.old_expression),b=listParts(f.new_expression);
   check("history array extension "+f.id,a.every((side,k)=>b[k].length===side.length+1&&JSON.stringify(side)===JSON.stringify(b[k].slice(0,side.length))));
  }
 }
 check("nineteen selected predicates transported",generic.length===19&&input.selected_field_transport.length===19);
 for(const f of input.selected_field_transport){
  check("selected generic field "+f.id,compact(generic[f.generic_index-1])===compact(f.generic_expression));
  check("selected exact substitution "+f.id,compact(instantiate(f.generic_expression))===compact(f.instantiated_expression));
  check("selected actual field "+f.id,compact(now[f.new_index-1])===compact(f.instantiated_expression)&&compact(f.actual_output_expression)===compact(now[f.new_index-1]));
 }
 check("original growing disjunction retained literally",now[26]===old[25]);
 check("history call exact nine original arguments",compact(d.body).includes(compact(hp.module+"."+hp.endpoint+" "+args.join(" "))));
 check("selected exact twelve supplied arguments",compact(d.body).includes(compact(sp.module+"."+sp.endpoint+" "+input.application_map.selected.arguments.join(" "))));
 check("selected rows exactly existing column sums",JSON.stringify(input.application_map.selected.arguments.slice(0,4))===JSON.stringify(["(columnSum v V)","(columnSum q W)","V","W"]));
 check("selected uses complete existing v-to-q join",input.application_map.selected.arguments[7]==="hvcols");
 check("explicit inherited output-width guard",d.body.includes("rw [hqwidth]\n    exact Nat.le_trans (by decide : 4 ≤ 6) hW6"));
 for(const e of input.application_map.selected.emission_guards){
  let pr="(List.cons.inj hrprefix)";for(let j=0;j<e.index;j++)pr="(List.cons.inj "+pr+".2)";pr+=".1";
  check("exact r prefix projection "+e.index,compact(d.body).includes(compact("have hr"+e.index+" : columnSum r W "+e.index+" = "+e.value+" := "+pr)));
  check("exact SAME q-to-r emission "+e.index,compact(d.body).includes(compact("have hq"+e.index+" : nextColumns (columnSum q W) W "+e.index+" = "+e.value+" := "+e.term)));
 }
 for(const h of input.history_witnesses){
  const expr="Canonical (orbit 196 ("+h.time+")) "+h.name+" "+h.width;
  check("same canonical clock "+h.name,compact(raw).includes(compact(expr))&&compact(hp.raw_type).includes(compact(expr)));
 }
 check("all three complete joins remain",["nextColumns (columnSum r W) W i = columnSum d W i","nextColumns (columnSum q W) W i = columnSum r W i","nextColumns (columnSum v V) V i = columnSum q W i"].every(x=>compact(raw).includes(compact(x))));
 check("all three original modes remain",["carry (columnSum r W) W = 0","carry (columnSum q W) W = 0","carry (columnSum v V) V = 1"].every(x=>compact(raw).includes(compact(x))));
 check("last-width same-cut corner retained",compact(raw).includes("(V=6→h=c)"));
 const ret=d.body.match(/  exact ⟨([\s\S]*?)⟩\s*$/);
 check("complete constructor has thirty-four facts and seven witnesses",!!ret&&ret[1].split(",").length===41);
 check("original r block returned directly",compact(d.body).includes("hcanonR,hra,hrng,hrwidth,hrcols,hrprefix,hrlow,hrhigh"));
 check("old v branch returned together with new full profile",compact(d.body).includes("hcanonV,hva,hvg,hvwidth,hvcols,hvbranches,a,c,h,ha,hc,hh,hvprefix,hvlow,hvhigh,hcorner"));
 let fwd=input.type_delta.before;for(const f of input.type_delta.frames){check("unique forward frame "+f.role,fwd.split(f.before).length===2);fwd=fwd.replace(f.before,f.after);}
 let rev=input.type_delta.after;for(const f of [...input.type_delta.frames].reverse()){check("unique inverse frame "+f.role,rev.split(f.after).length===2);rev=rev.replace(f.after,f.before);}
 check("complete public-type forward",fwd===raw);
 check("complete public-type inverse",rev===hp.raw_type);
 check("provider old type unchanged",input.type_delta.before===hp.raw_type&&input.type_delta.original_provider_type_unchanged===true);
 check("bounded ownership readback exact",input.ownership_claim.exact===true&&input.ownership_claim.readback.body===input.ownership_claim.body);
 check("history genuine-review gap not converted into approval",input.dependency_status.providers[0].genuine_source_review===null&&input.participation.history_provider_genuine_review_inferred===false);
 check("candidate pending genuine/native review",input.api.independent_source_approval===false&&input.api.native_acceptance===false);
 check("clock custody pending and not reacquired",input.dependency_status.transitive_clock.portable_object_custody==="UNRESOLVED"&&input.dependency_status.transitive_clock.new_acquisition_or_rebuild_requested===false);
 check("current native six remains unchanged",input.dependency_status.current_native_six_scope_unchanged===true&&input.dependency_status.candidate_selected_for_native===false);
 check("all runtime/original/intake/ref counts zero",["accepted_proof_reexecutions","new_scalar_proofs","new_scalar_enumerations","native_commands","original_endpoint_requests","binary_reads","intake_or_validator_invocations","ref_actions"].every(k=>input.dependency_status[k]===0));
 return{schema:"p196-actual-selected-history-author-checks-v1",status:checks.every(x=>x.pass)?"AUTHOR_STATIC_PASS_DEPENDENCIES_PENDING":"AUTHOR_STATIC_BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,blockers:checks.filter(x=>!x.pass).map(x=>x.name),dependency_blockers:["History-provider genuine source review unfinished","Transitive clock portable original-object custody unresolved","Provider and current native acceptance pending"],new_scalar_enumerations:0,native_execution:false,intake_or_validator_execution:false};
}
