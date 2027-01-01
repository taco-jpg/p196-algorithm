function reviewPositiveR(B,M){
 const H=Function(B[M.hash])(),Z=JSON.parse(B[M.helpers]),E=Function(Z.E+";return {apiDecl};")(),R=Function(Z.R+";return {maskLeanPreservingLength};")(),P=Function(B[M.parser])();
 const records=[],put=(id,pass)=>records.push({id,pass:!!pass}),eq=(id,a,b)=>put(id,JSON.stringify(a)===JSON.stringify(b)),pin=x=>typeof x==="string"?x:x.git_blob,cache={},ident=p=>cache[p]||(cache[p]=H.ident(B[p]));
 const compact=s=>R.maskLeanPreservingLength(s).replace(/\s+/g,""),clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd(),esc=s=>s.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const unwrap=s=>{s=compact(s);while(s.startsWith("(")&&s.endsWith(")")){let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1);}return s;};
 const fields=["bytes","sha256","git_blob"],decl=d=>{if(d.qualified!=="DecimalDigits.carry")return E.apiDecl(B[d.owner],d.name,d.owner);const m=B[d.owner].match(/^def carry \(q : Nat → Nat\) : Nat → Nat\n  \| 0 => 0\n  \| i \+ 1 => \(q i \+ carry q i\) \/ 10/m);if(!m)throw Error("Exact carry source missing");return{name:"carry",qualified:"DecimalDigits.carry",kind:"def",header:"def carry (q : Nat → Nat) : Nat → Nat",binders:"(q : Nat → Nat)",type:"Nat → Nat",args:["q"],arity:1,body:null,declaration:m[0],offset:m.index};};
 for(const row of M.inputs){put("input.present."+row.git_blob,typeof B[row.git_blob]==="string");for(const f of fields)eq("input."+row.git_blob+"."+f,ident(row.git_blob)[f],row[f]);}
 const A=JSON.parse(B[M.api]),V=JSON.parse(B[M.inverse]),src=B[M.source],pub=P.blocks(B[M.public]),full=P.blocks(B[M.full]),parent=P.blocks(B[M.parentFull]);
 eq("own.count",A.own_declarations.length,18);eq("used.count",A.supplied_and_used_contracts.length,86);
 function assertion(role,d,x){
  put(role+".audit."+d.qualified,!!x);if(!x)return;
  eq(role+".binders."+d.qualified,compact(x.binders),compact(d.binders));eq(role+".args."+d.qualified,x.args,d.args);
  if(d.qualified==="DecimalDigits.carry"){eq("carry.assertion",compact(x.type),"DecimalDigits.carryq=(funn=>matchnwith|0=>0|i+1=>(qi+DecimalDigits.carryqi)/10)");eq("carry.proof",compact(x.proof),"funextncasesn<;>rfl");}
  else if(d.kind==="def"&&compact(d.type)==="Prop"){const at=x.type.indexOf("↔");put(role+".iff."+d.qualified,at>=0);eq(role+".lhs."+d.qualified,compact(x.type.slice(0,at)),d.qualified+d.args.join(""));eq(role+".body."+d.qualified,unwrap(x.type.slice(at+1)),unwrap(clean(d.body)));eq(role+".proof."+d.qualified,x.proof,"exact Iff.rfl");}
  else if(d.kind==="def"){const at=x.type.indexOf("=");eq(role+".lhs."+d.qualified,compact(x.type.slice(0,at)),d.qualified+d.args.join(""));eq(role+".body."+d.qualified,unwrap(x.type.slice(at+1)),unwrap(clean(d.body)));eq(role+".proof."+d.qualified,x.proof,"exact rfl");}
  else {eq(role+".type."+d.qualified,compact(x.type),compact(d.type));eq(role+".proof."+d.qualified,compact(x.proof).replace(/^exact@/,"exact"),"exact"+d.qualified+d.args.join(""));}
 }
 for(const[role,ds]of[["own",A.own_declarations],["used",A.supplied_and_used_contracts]])for(const d of ds){
  const actual=decl(d);for(const f of["name","qualified","kind","header","binders","type","args","arity","body","declaration","offset"])eq("api."+role+"."+d.qualified+"."+f,actual[f],d[f]);
  if(role==="used")assertion(role,d,full.find(x=>x.query===d.qualified));
 }
 const counts=xs=>{const direct=xs.filter(x=>new RegExp("^exact @?"+esc(x.query)+"(?:\\s|$)").test(x.proof)).length;return[xs.length,xs.reduce((n,x)=>n+x.args.length,0),xs.length-direct,xs.filter(x=>/^(?:exact\s+)?(?:Iff\.rfl|rfl)$/.test(x.proof.trim())).length];};
 eq("public.counts",counts(pub),[3,47,2,2]);eq("full.counts",counts(full),[443,4376,256,250]);eq("parent.count",parent.length,440);
 const qs=b=>[...b.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 eq("public.queries",qs(B[M.public]),pub.map(x=>x.query));eq("full.queries",qs(B[M.full]),full.map(x=>x.query));eq("source.queries",qs(src),M.publicNames);
 for(const[k,p]of[["source",M.source],["public_audit",M.public],["full_audit",M.full]])eq("selection."+k,A.selected[k],ident(p));
 for(let i=0;i<parent.length;i++)eq("parent.literal."+i,full[i].block,parent[i].block);
 put("parent.complete.bytes",B[M.full].includes(B[M.parentFull]));
 for(const[i,n]of M.publicNames.entries()){const d=E.apiDecl(src,n,M.source),x=pub[i];eq("public.query."+n,x.query,d.qualified);assertion("own_public",d,x);put("public.namespace."+n,x.opens.includes(M.namespace));eq("full.own."+n,full[parent.length+i].block,x.block);}
 for(const line of src.match(/^open .+$/gm)||[])for(const p of[M.public,M.full])put("audit.open."+p+"."+line,B[p].includes(line+"\n"));
 eq("direct.import",(src.match(/^import\s+\S+/gm)||[]).map(x=>x.slice(7)),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineU11SigmaZero"]);
 const endpoint=E.apiDecl(src,M.endpoint,M.source),old=E.apiDecl(B[M.parentSource],M.parentEndpoint,M.parentSource);
 eq("endpoint.binders",endpoint.binders,old.binders);eq("endpoint.args",endpoint.args,old.args);eq("endpoint.arity",endpoint.arity,17);
 put("endpoint.whole_parent_first",compact(endpoint.type).startsWith("("+compact(old.type)+")∧"));eq("endpoint.parent_call_once",(endpoint.body.match(new RegExp("\\b"+M.parentEndpoint+"\\b","g"))||[]).length,1);
 for(const span of M.endpointSpans)put("endpoint.span."+span,endpoint.body.includes(span));
 const data=E.apiDecl(src,"HighNinePositiveRHistoryData",M.source);
 eq("data.complete",compact(data.body),"HighNineU11SigmaZeroDataLWPJaruvqhpgbcefscount∧(us=1→rs=10→count=1∧HighNinePositiveRAtLWParuvqhpgs)");
 const profile=E.apiDecl(src,"HighNinePositiveRAt",M.source);for(const span of M.profileSpans)put("profile."+span,profile.body.includes(span));
 for(const[k,v]of[["new_caller_premises",0],["new_exit",false],["new_count",false]])eq("original17."+k,A.original17[k],v);
 let forward=V.source.template,reverse=src;eq("copy.count",V.source.copies.length,12);
 for(const c of V.source.copies){const d=E.apiDecl(B[pin(c.owner)],c.name,pin(c.owner)),own=E.apiDecl(src,c.name,M.source);eq("copy.donor."+c.name,clean(d.declaration),c.declaration);eq("copy.target."+c.name,clean(own.declaration),c.declaration);eq("copy.id."+c.name,H.ident(c.declaration),c.identity);eq("copy.placeholder."+c.name,forward.split(c.placeholder).length-1,1);eq("copy.span."+c.name,reverse.split(c.declaration).length-1,1);forward=forward.replace(c.placeholder,c.declaration);reverse=reverse.replace(c.declaration,c.placeholder);}
 const pt=V.source.parent_type;eq("parent.type.owner",pin(pt.owner),M.parentSource);eq("parent.type.exact",pt.body,old.type);eq("parent.type.placeholder",forward.split(pt.placeholder).length-1,1);eq("parent.type.span",reverse.split(pt.body).length-1,1);forward=forward.replace(pt.placeholder,pt.body);reverse=reverse.replace(pt.body,pt.placeholder);eq("inverse.forward",forward,src);eq("inverse.reverse",reverse,V.source.template);eq("inverse.mutations",V.prior_source_mutations,0);
 const rename=JSON.parse(B[M.rename]);let rf=B[M.beforeSource],rr=src;eq("rename.spans",rename.spans.length,2);
 for(const[i,s]of rename.spans.entries()){eq("rename.forward.unique."+i,rf.split(s.before).length-1,1);rf=rf.replace(s.before,s.after);}
 for(const[i,s]of [...rename.spans].reverse().entries()){eq("rename.reverse.unique."+i,rr.split(s.after).length-1,1);rr=rr.replace(s.after,s.before);}
 eq("rename.forward",rf,src);eq("rename.reverse",rr,B[M.beforeSource]);eq("rename.not_observed_failure",rename.observed_compiler_failure,false);
 for(const d of A.own_declarations){const before=E.apiDecl(B[M.beforeSource],d.name,M.beforeSource);for(const f of["header","binders","type","args","arity"])eq("rename.contract."+d.name+"."+f,before[f],d[f]);if(d.kind==="def")eq("rename.body."+d.name,before.body,d.body);}
 const gen=Function("return "+B[M.generator])()({helper:B[M.generatorHelper],parser_carrier:B[M.generatorParser],source:src,parent_full:B[M.parentFull]});eq("generator.public",gen.publicBody,B[M.public]);eq("generator.full",gen.fullBody,B[M.full]);eq("generator.section",H.ident(gen.section),V.audits.own_section);
 for(const a of M.sourceSpans)put("physical."+a.id,E.apiDecl(src,a.name,M.source).body.includes(a.span));
 const raw=R.maskLeanPreservingLength(src);
 for(const f of["actual196_exclusion","whole_high_Q9_exclusion","raw_FirstGReturn_PostReturn","new_actual_wrapper","imported_Q18_equality","fixed_i"])eq("scope."+f,A.scope[f],false);
 eq("native",A.native,false);
 for(const bad of[/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/\bnative_decide\b/,/^axiom\s/m,/^import Mathlib/m])put("source.no."+String(bad),!bad.test(raw));
 put("endpoint.no_Q18_fixed_equality",!/\bj\s*=\s*i\s*\+\s*3\b/.test(raw));
 const supply=JSON.parse(B[M.supply]);eq("supply.new_caller_premises",supply.raw17.new_caller_premises,0);eq("supply.raw_Return",supply.raw17.raw_FirstGReturn_PostReturn,false);eq("supply.same_counts",supply.raw17.fresh_count,false);
 if(M.authorComplete){
  const C=JSON.parse(B[M.authorComplete]),receipt=JSON.parse(B[M.authorReceipt]);eq("author.members",C.members.length,M.authorMembers);for(const m of C.members){eq("author.record."+m.path,H.ident(m.body),m.identity);eq("author.standalone."+m.path,B[m.identity.git_blob],m.body);}eq("author.receipt",pin(receipt.complete),M.authorComplete);
  const report=JSON.parse(B[M.authorReport]);eq("author.total",report.total,M.authorTotal);eq("author.passed",report.passed,M.authorTotal);eq("author.failed",report.failed,0);
 }
 if(M.observerCorrection){
  const correction=JSON.parse(B[M.observerCorrection]),initial=JSON.parse(B[M.initialAuthorReport]);
  eq("author.initial.total",initial.total,7791);eq("author.initial.passed",initial.passed,7787);eq("author.initial.failed",initial.failed,4);
  eq("author.initial.findings",initial.records.filter(x=>!x.pass).map(x=>x.id),M.initialFindingIds);
  for(const [label,beforePin,afterPin,spans] of [["checker",M.initialAuthorChecker,M.authorChecker,correction.checker_spans],["manifest",M.initialAuthorInputs,M.authorInputs,correction.manifest_spans]]){
   let f=B[beforePin],r=B[afterPin];eq("observer."+label+".spans",spans.length,1);
   for(const [i,s] of spans.entries()){eq("observer."+label+".forward.unique."+i,f.split(s.before).length-1,1);f=f.replace(s.before,s.after);}
   for(const [i,s] of [...spans].reverse().entries()){eq("observer."+label+".reverse.unique."+i,r.split(s.after).length-1,1);r=r.replace(s.after,s.before);}
   eq("observer."+label+".forward",f,B[afterPin]);eq("observer."+label+".reverse",r,B[beforePin]);
  }
  eq("observer.candidate_unchanged",correction.source_audits_api_changed,false);eq("observer.not_Lean_failure",correction.proof_failure,false);
  const history=JSON.parse(B[M.authorHistory]);put("author.history.native_present",Object.prototype.hasOwnProperty.call(history,"native"));eq("author.history.native_zero",history.native,0);
  const binding=JSON.parse(B[M.parentPeerBinding]);eq("parent.peer.source",binding.parent_source,ident(M.parentSource));eq("parent.peer.selected_child",binding.selected_child,ident(M.source));
  for(const [field,p]of [["peer_decision",M.parentPeerDecision],["peer_complete",M.parentPeerComplete],["peer_receipt",M.parentPeerReceipt]])eq("parent.peer."+field,binding[field],ident(p));
  eq("parent.peer.pending_preserved",binding.original_pending_preserved,true);eq("parent.peer.source_audits_changed",binding.source_audits_changed,false);
  const equations=JSON.parse(B[M.equations]);for(const x of equations.linear_rearrangements)eq("equation."+x.id,x.left.map((v,i)=>v-x.right[i]),x.left_minus_right);
  eq("equations.rho",equations.exact_endpoint.rho,1);eq("equations.count",equations.exact_endpoint.count,1);eq("equations.j_preserved",equations.exact_endpoint.original_j_preserved,true);eq("equations.realizability_not_claimed",equations.exact_endpoint.realizability,false);
 }
 const failed=records.filter(x=>!x.pass).length;
 return{schema:"p196.independent_positive_R_report.v1",status:failed?"CHANGES_REQUESTED_SOURCE_DATA_ONLY":M.authorComplete?"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED":"PRELIMINARY_SOURCE_API_PASS_AUTHOR_CUSTODY_PENDING",selected:ident(M.source),total:records.length,passed:records.length-failed,failed,records,execution:{cloud_javascript_source_data:true,lean:false,native:false,host:false,provider:false,ref:false,enumeration:false}};
}
