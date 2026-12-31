(function(input,H){
function decl(s,n){
 const name=n.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const m=new RegExp("^(?:private )?(?:protected )?(?:noncomputable )?(?:def|theorem|structure|abbrev|lemma) "+name+"(?=[\\s(:{])","m").exec(s);
 if(!m)return null;
 const tail=s.slice(m.index+m[0].length);
 const e=/\n(?:private |protected |noncomputable )?(?:def|theorem|structure|abbrev|lemma) |\n#print |\nend(?:\s|$)/.exec(tail);
 return s.slice(m.index,e?m.index+m[0].length+e.index:s.length).trim();
}
function scanLean(text){
 let out="",i=0,block=0,str=false;
 while(i<text.length){
  if(block){if(text.slice(i,i+2)==="/-"){block++;i+=2;}else if(text.slice(i,i+2)==="-/"){block--;i+=2;}else{out+=text[i]==="\n"?"\n":" ";i++;}continue;}
  if(str){if(text[i]==="\\"&&i+1<text.length){out+="  ";i+=2;continue;}if(text[i]==='"')str=false;out+=" ";i++;continue;}
  if(text.slice(i,i+2)==="/-"){block=1;out+="  ";i+=2;continue;}
  if(text.slice(i,i+2)==="--"){while(i<text.length&&text[i]!=="\n"){out+=" ";i++;}continue;}
  if(text[i]==='"'){str=true;out+=" ";i++;continue;}
  out+=text[i++];
 }
 return out;
}
function binderArgs(binders){
 const s=scanLean(binders),ans=[];let i=0;
 while(i<s.length){
  if(/\s/.test(s[i])){i++;continue;}
  if(!"([{".includes(s[i]))throw Error("unexpected binder "+s.slice(i,i+40));
  const start=i,stack=[s[i]];i++;let colon=-1;
  while(i<s.length&&stack.length){const c=s[i];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){const t=stack.pop();if("([{".indexOf(t)!==")]}".indexOf(c))throw Error("mismatched binder");}else if(c===":"&&stack.length===1&&colon<0)colon=i;i++;}
  if(stack.length)throw Error("unterminated binder");
  if(colon<0)throw Error("binder without type");
  ans.push(...s.slice(start+1,colon).trim().split(/\s+/));
 }
 return ans;
}
function balanced(s){
 s=scanLean(s);const stack=[];
 for(const c of s){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){if(!stack.length||"([{".indexOf(stack.pop())!==")]}".indexOf(c))return false;}}
 return !stack.length;
}
function topAssign(s){
 const t=scanLean(s),stack=[];
 for(let i=0;i<t.length-1;i++){const c=t[i];if("([{".includes(c))stack.push(c);else if(")]}".includes(c))stack.pop();else if(!stack.length&&t.slice(i,i+2)===":=")return i;}
 return -1;
}
function examples(audit){
 const starts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);return starts.map((p,i)=>audit.slice(p,starts[i+1]??audit.length).trim());
}

function trimOwnerDecl(s,n){
 const d=decl(s,n); if(!d)throw Error("missing declaration "+n);
 const e=d.indexOf("\n\n/--"); return (e<0?d:d.slice(0,e)).trim();
}
function topColon(s){
 const t=scanLean(s),stack=[];
 for(let i=0;i<t.length;i++){const c=t[i];if("([{".includes(c))stack.push(c);else if(")]}".includes(c))stack.pop();else if(!stack.length&&c===":"&&t[i+1]!=="=")return i;}
 return -1;
}
function apiDecl(s,n,owner,kindOverride){
 const d=trimOwnerDecl(s,n),start=s.indexOf(d);
 if(start<0)throw Error("nonliteral declaration "+n);
 const ns=[...s.slice(0,start).matchAll(/^namespace\s+([^\n]+)$/gm)].at(-1)?.[1].trim()||"";
 const kind=kindOverride||(/^(?:private )?(\w+)/.exec(d)?.[1]);
 let p=topAssign(d),header=p<0?d:d.slice(0,p).trim();
 if(kind==="structure")header=d.slice(0,d.indexOf(" where")).trim();
 if(n==="carry")header="def carry (q : Nat → Nat) : Nat → Nat";
 const rest=header.replace(new RegExp("^(?:private )?(?:def|theorem|structure)\\s+"+n+"\\b"),"").trim();
 const c=topColon(rest);if(c<0)throw Error("missing type colon "+n);
 const binders=rest.slice(0,c).trim(),type=rest.slice(c+1).trim(),args=binderArgs(binders);
 const opens=[...s.matchAll(/^open .+$/gm)].map(m=>m[0]);
 return {name:n,qualified:ns+"."+n,namespace:ns,kind,header,binders,type,args,arity:args.length,
  body:p<0?null:d.slice(p+2).trim(),declaration:d,owner,offset:start,opens:[...new Set(opens)]};
}
function publicExample(d){
 if(d.kind==="theorem")return d.header.replace(new RegExp("^theorem\\s+"+d.name+"\\b"),"example")+" := by\n  exact "+d.qualified+" "+d.args.join(" ");
 const op=d.type==="Prop"?"↔":"=";
 return "example "+d.binders+" :\n    "+d.qualified+" "+d.args.join(" ")+" "+op+"\n    ("+d.body+") := by\n  exact "+(op==="↔"?"Iff.rfl":"rfl");
}

const checks=[];
function check(name,pass){checks.push({name,pass:!!pass});}
function identEq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function combine(files){return [...new Set(files.flatMap(s=>s.split("\n").filter(x=>x.startsWith("import "))))].join("\n")+"\n\n"+files.map(s=>s.split("\n").filter(x=>!x.startsWith("import ")).join("\n").replace(/^\n+/,"")).join("\n");}
function delimit(s){return s.split("\n").map(line=>/^\s*(?:\()?let\s.+:=.+[^;]\s*$/.test(line)?line+";":line).join("\n");}
function formatted(d){return d.kind==="theorem"?publicExample(d):publicExample({...d,body:delimit(d.body)});}
for(const [name,x] of Object.entries(input))check("whole_identity:"+name,identEq(H.ident(x.body),x.identity));
const api=JSON.parse(input.api.body),inv=JSON.parse(input.inverse.body),graph=JSON.parse(input.graph.body),history=JSON.parse(input.history.body),premise=JSON.parse(input.premise.body);
const raw=input.raw.body,actual=input.actual.body;
for(const d of api.new_public){
 const source=d.owner.git_blob===input.raw.identity.git_blob?raw:actual;
 const a=apiDecl(source,d.name,d.owner);
 for(const f of ["header","binders","type","body","qualified","arity"])check("new_literal:"+d.name+":"+f,a[f]===d[f]);
 check("new_ordered_args:"+d.name,JSON.stringify(a.args)===JSON.stringify(d.args));
 const audit=d.owner.git_blob===input.raw.identity.git_blob?input.rawAudit.body:input.actualAudit.body;
 check("new_full_assertion:"+d.name,audit.includes(formatted(d)));
 check("new_axiom_query:"+d.name,audit.includes("#print axioms "+d.qualified+"\n"));
}
const ownerBodies=new Map([input.first,input.post,input.uniform].map(o=>[o.identity.git_blob,o.body]));
for(const d of api.additional_imported){
 const s=ownerBodies.get(d.owner.git_blob);
 const a=apiDecl(s,d.name,d.owner);
 for(const f of ["header","binders","type","body","qualified","arity"])check("imported_literal:"+d.name+":"+f,a[f]===d[f]);
 check("imported_ordered_args:"+d.name,JSON.stringify(a.args)===JSON.stringify(d.args));
 check("imported_full_assertion:"+d.name,input.extraAudit.body.includes(formatted(d)));
 check("imported_axiom_query:"+d.name,input.extraAudit.body.includes("#print axioms "+d.qualified+"\n"));
}
for(const d of api.private_copies){
 check("private_parent_literal:"+d.name,decl(input.parentRaw.body,d.name)===d.declaration);
 check("private_selected_literal:"+d.name,decl(raw,d.name)===d.declaration);
}
check("actual_transport_copy_parent",input.parentActual.body.includes(api.literal_transport_copy.body));
check("actual_transport_copy_selected",actual.includes(api.literal_transport_copy.body));
const root=api.new_public.find(d=>d.name==="retain_same_ten_continuation");
const prior=apiDecl(input.parentActual.body,"retain_same_ten_zero_exclusion",input.parentActual.identity);
check("original_nine_binders",root.binders===prior.binders&&root.arity===9);
check("original_nine_premise_map",premise.original_inputs.count===9&&premise.original_inputs.new_inputs===0&&premise.original_inputs.binders===root.binders);
check("parent_call_once",actual.split("have parent := retain_same_ten_zero_exclusion t P d p g ht old fourth start").length===2);
for(const j of inv.same_predicate_body_joins){
 const before=apiDecl(input.parentActual.body,j.parent,input.parentActual.identity).body;
 const after=api.new_public.find(d=>d.name===j.selected).body;
 check("whole_parent_body:"+j.selected,before===j.parent_body);
 check("whole_parent_forward:"+j.selected,after===j.prefix+before+j.suffix);
 check("whole_parent_reverse:"+j.selected,after.slice(j.prefix.length,after.length-j.suffix.length)===before);
}
const post=apiDecl(input.post.body,"same_post_return",input.post.identity);
const historical=apiDecl(input.postOriginal.body,"same_post_return",input.postOriginal.identity);
check("post_public_header_unchanged",post.header===historical.header);
check("post_entire_public_conclusion",api.new_public.find(d=>d.name==="RetainedPostReturn").body===post.type);
check("post_exact_call",actual.includes("same_post_return U P (columnSum w U) (columnSum d P) p g\n          (3 + k) returnIndex ctxU first"));
check("post_no_new_return_choice",!actual.includes("least_g_return")&&!actual.includes("same_first_return"));
check("post_physical_terminal_preserved",post.type.includes("r = W")&&post.type.includes("r + 1 = W"));
check("post_following_nine_conditional",post.type.includes("15 ≤ g r → g (r + 1) = 9 →"));
for(const a of inv.additions){
 const found=Object.values(input).find(o=>o.identity.git_blob===a.identity.git_blob);
 check("additive_body:"+a.path,!!found&&found.body===a.body&&identEq(H.ident(a.body),a.identity));
}
check("public_audit_assembly",combine([input.rawAudit.body,input.actualAudit.body])===input.publicAudit.body);
check("whole_audit_assembly",combine([input.parentAudit.body,input.rawAudit.body,input.actualAudit.body,input.extraAudit.body])===input.fullAudit.body);
const count=(s)=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
for(const [key,scope]of [["rawAudit","raw"],["actualAudit","actual"],["publicAudit","public"],["extraAudit","additional_imported"],["fullAudit","whole"]]){
 const names=count(input[key].body);
 check("audit_query_count:"+scope,names.length===api.inventory[scope].queries);
 check("audit_query_unique:"+scope,new Set(names).size===names.length);
 check("audit_complete_examples:"+scope,examples(input[key].body).length===names.length);
}
check("raw_argument_count",api.new_public.filter(d=>d.owner.git_blob===input.raw.identity.git_blob).reduce((n,d)=>n+d.arity,0)===41);
check("actual_argument_count",api.new_public.filter(d=>d.owner.git_blob===input.actual.identity.git_blob).reduce((n,d)=>n+d.arity,0)===47);
check("imported_argument_count",api.additional_imported.reduce((n,d)=>n+d.arity,0)===51);
check("whole_argument_sum",624+41+47+51===api.inventory.whole.arguments&&api.inventory.whole.arguments===763);
const bodyCount=examples(input.fullAudit.body).filter(e=>{const p=topAssign(e);const b=p<0?"":e.slice(p+2);return /\brfl\b/.test(b)||b.includes("h.width, h.columns, h.carry_bounds, h.digits");}).length;
check("whole_body_count",bodyCount===72);
check("inherited_erratum_retained",!input.fullAudit.body.includes("set_option maxRecDepth 100000 in")&&!input.fullAudit.body.includes("set_option maxHeartbeats 0 in"));
check("five_imported_let_assertions",api.imported_let_delimiters.length===5);
check("six_explicit_let_delimiters",api.imported_let_delimiters.reduce((n,d)=>n+(d.audit_body.match(/;\n/g)||[]).length,0)===6);
for(const d of api.imported_let_delimiters){
 check("let_body_source_literal:"+d.qualified,api.additional_imported.find(a=>a.qualified===d.qualified).body===d.definition_body);
 check("let_delimiter_forward:"+d.qualified,delimit(d.definition_body)===d.audit_body);
 check("let_delimiter_inverse:"+d.qualified,d.audit_body.replace(/;(?=\n)/g,"")===d.definition_body);
}
for(const [n,s]of [["raw",raw],["actual",actual],["whole_audit",input.fullAudit.body]]){
 check("balanced:"+n,balanced(s));
 check("no_admission_hole:"+n,!/\b(?:sorry|admit|native_decide)\b/.test(scanLean(s))&&!/^\s*axiom\s/m.test(scanLean(s)));
}
for(const [n,s]of [["raw",raw],["actual",actual]]){
 check("strict_options:"+n,s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 check("no_resource_change:"+n,!/maxHeartbeats|maxRecDepth/.test(s));
}
const imports=s=>s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
check("new_graph_nodes",graph.nodes.length===2&&graph.new_nodes===2);
check("new_graph_edges",graph.nodes.reduce((n,x)=>n+x.imports.length,0)===4&&graph.new_project_edges===4);
check("raw_exact_imports",JSON.stringify(imports(raw))===JSON.stringify(graph.nodes[0].imports));
check("actual_exact_imports",JSON.stringify(imports(actual))===JSON.stringify(graph.nodes[1].imports));
check("selected_post_source",graph.post_return.source.git_blob===input.post.identity.git_blob&&input.post.identity.git_blob==="7362c06975febbc82495338138d618f525457cfb");
check("post_admission_scope",graph.post_return.admission_object_reacquired_here===false&&graph.post_return.qualification.admission==="6e9bd2cd577621315924046efd965814f4bd03b9");
check("arbitrary_cut_header",raw.includes("(i : Nat)")&&raw.includes("(hi : i + 1 < W)")&&!raw.includes("(hi0 : 0 < i) (hi : i + 1 < W)"));
check("same_flat_shift",raw.includes("TwoTenSuccessorAt W P q h p g u v (i + 1)")&&raw.includes("have nextFlat : FlatNineAt P h p g j"));
check("true_low_reflected_maps",["actual_back W u j","actual_back W v j","actual_back W q j","actual_back P h j","actual_back P p j","actual_ng_eq W u j","actual_ng_eq W v j","actual_growing_eq W q j","actual_ng_eq P h j","actual_ng_eq P p j"].every(x=>raw.includes(x)));
check("reflected_previous_q_index",raw.includes("have previous : j - 1 = i")&&raw.includes("rw [qh j (by omega), previous, q10, qlj, qb] at eqQ"));
check("bounded_q_and_h",raw.includes("have qcap : q j ≤ 17")&&raw.includes("have hcap : h j ≤ 9"));
check("both_successor_phases",raw.includes("u j = 7 ∧ v j = 14 ∧ q j = 8")&&raw.includes("u j = 9 ∧ v j = 18 ∧ q j = 17"));
check("actual_guard_supplies_next_band",raw.includes("nine_band_step P g i ag gend guard")&&raw.includes("have nextBand : NineBandAt P g j"));
check("both_physical_centers",raw.includes("nine_state_not_at_center P g j (Or.inl center)")&&raw.includes("nine_state_not_at_center P g j (Or.inr center)"));
check("actual_room_internal",actual.includes("have hL : 7 ≤ L := joined.1")&&actual.includes("have hMU : M = U := ports.1")&&actual.includes("have hLM : L + 1 = M := ports.2.2.2.1"));
check("actual_state_from_same_small",actual.includes("have following := (small q17).2")&&actual.includes("have two := smallU.2.2.2.1 u2"));
check("actual_h_p_inlets_derived",actual.includes("have cuts := same_nine_fifth_cuts")&&actual.includes("rcases cuts with ⟨hl5, _hb5, pl5, _pb5⟩"));
check("actual_raw_transport_supplied",actual.includes("p g (columnSum u U) (columnSum v U) 5 ctxU huA hvAU\n        uend vendU uvU vqU (by omega) state"));
check("old_low_exit_alignment",actual.includes("have k2 : k = 2 := by omega")&&actual.includes("have prior := before 2 (by omega)"));
check("continued_exit_lower_bound",actual.includes("have nine6 : g 6 = 9")&&actual.includes("(u 5 = 2 → 4 ≤ k)"));
check("return_index_retained",actual.includes("FirstGReturn P g 5 returnIndex")&&actual.includes("RetainedPostReturn W P q h p g (3 + k) returnIndex"));
check("no_new_ancestry_calls",!actual.includes("previous_columns")&&!actual.includes("canonical_unique"));
check("original_pointwise_scope_explicit",premise.supplied_exit_semantics.includes("No selected return exists")&&premise.new_return_choices===0&&premise.new_canonical_choices===0);
const firstRaw=raw.replace(history.unpublished_raw_refinement.after,history.unpublished_raw_refinement.before);
check("unpublished_raw_inverse",identEq(H.ident(firstRaw),history.unpublished_raw_first_identity));
check("lookup_error_honest",history.prior_literal_owner_lookup.classification.includes("No body was returned or selected")&&history.prior_literal_owner_lookup.selected_source.git_blob===input.post.identity.git_blob);
const failed=checks.filter(x=>!x.pass);
return {status:failed.length?"AUTHOR_DATA_CHECKS_FAILED":"AUTHOR_DATA_CHECKS_PASS_SOURCE_ONLY",checks,total:checks.length,passed:checks.length-failed.length,failed,inventory:api.inventory,native_runs:0,parser_runs:0,host_actions:0,finite_sweeps:0};
})