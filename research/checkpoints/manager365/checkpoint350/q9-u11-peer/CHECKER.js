function reviewU11Recovered(B,M){
 const H=Function(B[M.hash])(),Z=JSON.parse(B[M.helpers]),E=Function(Z.E+";return {apiDecl};")(),R=Function(Z.R+";return {maskLeanPreservingLength};")(),P=Function(B[M.parser])();
 const records=[],put=(id,pass)=>records.push({id,pass:!!pass}),eq=(id,a,b)=>put(id,JSON.stringify(a)===JSON.stringify(b)),pin=x=>typeof x==="string"?x:x.git_blob,cache={},ident=p=>cache[p]||(cache[p]=H.ident(B[p]));
 const compact=s=>R.maskLeanPreservingLength(s).replace(/\s+/g,""),clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd(),esc=s=>s.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const unwrap=s=>{s=compact(s);while(s.startsWith("(")&&s.endsWith(")")){let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1);}return s;};
 const fields=["bytes","sha256","git_blob"],decl=d=>{if(d.qualified!=="DecimalDigits.carry")return E.apiDecl(B[d.owner],d.name,d.owner);const m=B[d.owner].match(/^def carry \(q : Nat → Nat\) : Nat → Nat\n  \| 0 => 0\n  \| i \+ 1 => \(q i \+ carry q i\) \/ 10/m);if(!m)throw Error("Exact carry source missing");return{name:"carry",qualified:"DecimalDigits.carry",kind:"def",header:"def carry (q : Nat → Nat) : Nat → Nat",binders:"(q : Nat → Nat)",type:"Nat → Nat",args:["q"],arity:1,body:null,declaration:m[0],offset:m.index};};
 for(const row of M.inputs){put("input.present."+row.git_blob,typeof B[row.git_blob]==="string");for(const f of fields)eq("input."+row.git_blob+"."+f,ident(row.git_blob)[f],row[f]);}
 const A=JSON.parse(B[M.api]),V=JSON.parse(B[M.inverse]),src=B[M.source],pub=P.blocks(B[M.public]),full=P.blocks(B[M.full]),parent=P.blocks(B[M.parentFull]);
 eq("own.count",A.own_declarations.length,12);eq("used.count",A.supplied_and_used_contracts.length,83);
 for(const[role,ds]of[["own",A.own_declarations],["used",A.supplied_and_used_contracts]])for(const d of ds){
  const actual=decl(d);for(const f of["name","qualified","kind","header","binders","type","args","arity","body","declaration","offset"])eq("api."+role+"."+d.qualified+"."+f,actual[f],d[f]);
  if(role!=="used")continue;const x=full.find(x=>x.query===d.qualified);put("used.audit."+d.qualified,!!x);if(!x)continue;
  eq("used.binders."+d.qualified,compact(x.binders),compact(d.binders));eq("used.args."+d.qualified,x.args,d.args);
  if(d.qualified==="DecimalDigits.carry"){eq("carry.assertion",compact(x.type),"DecimalDigits.carryq=(funn=>matchnwith|0=>0|i+1=>(qi+DecimalDigits.carryqi)/10)");eq("carry.proof",compact(x.proof),"funextncasesn<;>rfl");}
  else if(d.kind==="def"&&compact(d.type)==="Prop"){eq("used.body."+d.qualified,unwrap(x.type.slice(x.type.indexOf("↔")+1)),unwrap(clean(d.body)));eq("used.proof."+d.qualified,x.proof,"exact Iff.rfl");}
  else if(d.kind==="def"){const at=x.type.indexOf("=");eq("used.lhs."+d.qualified,compact(x.type.slice(0,at)),d.qualified+d.args.join(""));eq("used.body."+d.qualified,unwrap(x.type.slice(at+1)),unwrap(clean(d.body)));eq("used.proof."+d.qualified,x.proof,"exact rfl");}
  else{eq("used.type."+d.qualified,compact(x.type),compact(d.type));eq("used.proof."+d.qualified,compact(x.proof).replace(/^exact@/,"exact"),"exact"+d.qualified+d.args.join(""));}
 }
 const counts=xs=>{const direct=xs.filter(x=>new RegExp("^exact @?"+esc(x.query)+"(?:\\s|$)").test(x.proof)).length;return[xs.length,xs.reduce((n,x)=>n+x.args.length,0),xs.length-direct,xs.filter(x=>/^(?:exact\s+)?(?:Iff\.rfl|rfl)$/.test(x.proof.trim())).length];};
 eq("public.counts",counts(pub),[3,47,2,2]);eq("full.counts",counts(full),[440,4329,254,248]);eq("parent.count",parent.length,437);
 const qs=b=>[...b.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 eq("public.queries",qs(B[M.public]),pub.map(x=>x.query));eq("full.queries",qs(B[M.full]),full.map(x=>x.query));eq("source.queries",qs(src),M.publicNames);
 for(const[k,p]of[["source",M.source],["public_audit",M.public],["full_audit",M.full]])eq("selection."+k,A.selected[k],ident(p));
 for(let i=0;i<parent.length;i++)eq("parent.literal."+i,full[i].block,parent[i].block);
 put("parent.complete.bytes",B[M.full].includes(B[M.parentFull]));
 for(const[i,n]of M.publicNames.entries()){const d=E.apiDecl(src,n,M.source),x=pub[i];eq("public.query."+n,x.query,d.qualified);eq("public.binders."+n,x.binders,d.binders);eq("public.args."+n,x.args,d.args);put("public.namespace."+n,x.opens.includes(M.namespace));eq("full.own."+n,full[parent.length+i].block,x.block);}
 for(const line of src.match(/^open .+$/gm)||[])for(const p of[M.public,M.full])put("audit.open."+p+"."+line,B[p].includes(line+"\n"));
 eq("direct.import",(src.match(/^import\s+\S+/gm)||[]).map(x=>x.slice(7)),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineZeroRExclusion"]);
 const endpoint=E.apiDecl(src,M.endpoint,M.source),old=E.apiDecl(B[M.parentSource],"high_nine_zero_r_from_older_history",M.parentSource);
 eq("endpoint.binders",endpoint.binders,old.binders);eq("endpoint.args",endpoint.args,old.args);eq("endpoint.arity",endpoint.arity,17);
 put("endpoint.whole_parent_first",compact(endpoint.type).startsWith("("+compact(old.type)+")∧"));eq("endpoint.parent_call_once",(endpoint.body.match(/\bhigh_nine_zero_r_from_older_history\b/g)||[]).length,1);
 for(const span of M.endpointSpans)put("endpoint.span."+span,endpoint.body.includes(span));
 const data=E.apiDecl(src,"HighNineU11SigmaZeroData",M.source);eq("data.complete",compact(data.body),"HighNineZeroRExcludedDataLWPJaruvqhpgbcefscount∧(us=11→carryr(s+1)=0→HighNineU11SigmaZeroProfileLWParuvqhpgs)");
 const profile=E.apiDecl(src,"HighNineU11SigmaZeroProfile",M.source);for(const span of M.profileSpans)put("profile."+span,profile.body.includes(span));
 for(const[k,v]of[["new_caller_premises",0],["new_exit",false],["new_count",false]])eq("original17."+k,A.original17[k],v);
 let forward=V.source.template,reverse=src;eq("copy.count",V.source.copies.length,6);
 for(const c of V.source.copies){const d=E.apiDecl(B[pin(c.owner)],c.name,pin(c.owner)),own=E.apiDecl(src,c.name,M.source);eq("copy.donor."+c.name,clean(d.declaration),c.declaration);eq("copy.target."+c.name,clean(own.declaration),c.declaration);eq("copy.id."+c.name,H.ident(c.declaration),c.identity);eq("copy.placeholder."+c.name,forward.split(c.placeholder).length-1,1);eq("copy.span."+c.name,reverse.split(c.declaration).length-1,1);forward=forward.replace(c.placeholder,c.declaration);reverse=reverse.replace(c.declaration,c.placeholder);}
 const ad=V.source.adapted,donor=E.apiDecl(B[ad.original.owner],ad.original.name,ad.original.owner),target=E.apiDecl(src,ad.selected.name,M.source);eq("adapted.donor",donor.declaration,ad.original.declaration);eq("adapted.target",target.declaration,ad.selected.declaration);let af=donor.declaration,ar=target.declaration;eq("adapted.span.count",ad.spans.length,2);
 for(const[i,s]of ad.spans.entries()){eq("adapted.forward.unique."+i,af.split(s.before).length-1,1);af=af.replace(s.before,s.after);}
 for(const[i,s]of [...ad.spans].reverse().entries()){eq("adapted.reverse.unique."+i,ar.split(s.after).length-1,1);ar=ar.replace(s.after,s.before);}
 eq("adapted.forward",af,target.declaration);eq("adapted.reverse",ar,donor.declaration);put("adapted.prefix.original",donor.body.startsWith(ad.exact_body_prefix));put("adapted.prefix.selected",target.body.startsWith(ad.exact_body_prefix));eq("adapted.prefix.id",H.ident(ad.exact_body_prefix),ad.prefix_identity);
 eq("adapted.placeholder.unique",forward.split(ad.placeholder).length-1,1);eq("adapted.selected.unique",reverse.split(target.declaration).length-1,1);forward=forward.replace(ad.placeholder,target.declaration);reverse=reverse.replace(target.declaration,ad.placeholder);
 const pt=V.source.parent_type;eq("parent.type.owner",pin(pt.owner),M.parentSource);eq("parent.type.exact",pt.body,old.type);eq("parent.type.placeholder",forward.split(pt.placeholder).length-1,1);eq("parent.type.span",reverse.split(pt.body).length-1,1);forward=forward.replace(pt.placeholder,pt.body);reverse=reverse.replace(pt.body,pt.placeholder);eq("inverse.forward",forward,src);eq("inverse.reverse",reverse,V.source.template);eq("inverse.mutations",V.prior_source_mutations,0);
 const gen=Function("return "+B[M.generator])()({helper:B[M.generatorHelper],parser_carrier:B[M.generatorParser],source:src,parent_full:B[M.parentFull]});eq("generator.public",gen.publicBody,B[M.public]);eq("generator.full",gen.fullBody,B[M.full]);eq("generator.section",H.ident(gen.section),V.audits.own_section);
 for(const a of M.sourceSpans)put("physical."+a.id,E.apiDecl(src,a.name,M.source).body.includes(a.span));
 const eqs=JSON.parse(B[M.equations]);for(const x of eqs.linear_rearrangements)eq("symbolic."+x.id,x.left.map((v,i)=>v-x.right[i]),x.left_minus_right);
 eq("survivors",eqs.retained_modes,[{rho:0,next_R:9,mode:"original exceptional",next_ordinary:0,next_reflected:1},{rho:1,next_R:4,mode:"original regular",next_ordinary:0,next_reflected:1}]);
 for(const f of["actual196_exclusion","whole_U11_exclusion","raw_FirstGReturn_PostReturn","new_actual_wrapper"])eq("scope."+f,A.scope[f],false);eq("native",A.native,false);
 for(const bad of[/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/\bnative_decide\b/,/^axiom\s/m,/^import Mathlib/m])put("source.no."+String(bad),!bad.test(R.maskLeanPreservingLength(src)));
 const C=JSON.parse(B[M.authorComplete]),receipt=JSON.parse(B[M.authorReceipt]);eq("author.members",C.members.length,16);for(const m of C.members){eq("author.record."+m.path,H.ident(m.body),m.identity);eq("author.standalone."+m.path,B[m.identity.git_blob],m.body);}eq("author.receipt",pin(receipt.complete),M.authorComplete);
 const report=JSON.parse(B[M.authorReport]);eq("author.total",report.total,7423);eq("author.passed",report.passed,7423);eq("author.failed",report.failed,0);
 const failed=records.filter(x=>!x.pass).length;return{schema:"p196.independent_u11_recovered_report.v1",status:failed?"CHANGES_REQUESTED_SOURCE_DATA_ONLY":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",selected:ident(M.source),total:records.length,passed:records.length-failed,failed,records,recovery:"New saved successor checker after runtime loss; the earlier unpublished2403 result is historical evidence only.",execution:{cloud_javascript_source_data:true,lean:false,native:false,host:false,provider:false,ref:false,enumeration:false}};
}
