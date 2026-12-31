function reviewRootFourteen(I){
 const H=Function(I.hash.body)(),P=Function(I.parser.body)(),A=Function(I.auditReader.body+";return audits;")();
 const rows=[],small=v=>{const s=typeof v==="string"?v:JSON.stringify(v);return s&&s.length>180?{identity:H.ident(s)}:v;};
 const eq=(name,a,b)=>rows.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:small(a),expected:small(b)});
 const ok=(name,a)=>eq(name,Boolean(a),true);
 const clean=b=>P.scan(b).map(d=>{const z=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return{...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};});
 const replaceCore=b=>b.replace(/^([ \t]*)by_contra ([A-Za-z_][A-Za-z_0-9']*)[ \t]*$/gm,(_,i,n)=>i+"apply Classical.byContradiction\n"+i+"intro "+n);
 for(const [k,r]of Object.entries(I))eq("input whole identity:"+k,H.ident(r.body),r.identity);
 const c=JSON.parse(I.complete.body),receipt=JSON.parse(I.receipt.body),inv=JSON.parse(I.inverse.body),api=JSON.parse(I.api.body),sites=JSON.parse(I.sites.body).sites;
 eq("author complete exact pin",I.complete.identity.git_blob,"45ed5b91a7418135a9c7cf8dcf2a27d4508fdb50");
 eq("author receipt binds complete",receipt.complete,I.complete.identity);
 eq("author receipt member count",receipt.member_count,c.records.length);
 eq("author member count",c.records.length,12);
 for(const [j,r]of c.records.entries()){
  eq("author member hash:"+r.path,H.ident(r.body),r.identity);
  eq("author receipt member:"+j,receipt.members[j],{path:r.path,identity:r.identity});
 }
 eq("selected sources in complete",c.selected,JSON.parse(I.decision.body).selected);
 eq("two source files",inv.edits.length,2);
 eq("replacement counts",inv.edits.map(e=>e.spans.length),[9,5]);
 eq("independent positive-goal inventory",sites.length,14);
 eq("external diagnostic actually unknown tactic",I.externalLog.body.includes(":29:3: error: unknown tactic"),true);
 eq("external source actual failed line",I.externalSource.body.split("\n")[28].trim(),"by_contra small");
 eq("owned compile not inferred",inv.reason.owned_compile_attempted,false);
 eq("Foundation import remains Std",I.foundation.body.split("\n")[0],"import Std");
 eq("core proof term existing Foundation uses",(P.mask(I.foundation.body).match(/\bapply Classical\.byContradiction\b/g)||[]).length,4);
 const allDefs=[],changedOwners=[],allPublic=[];
 for(let j=0;j<2;j++){
  const e=inv.edits[j],b=I["before"+j].body,a=I["after"+j].body;
  eq("old identity:"+j,H.ident(b),e.original);
  eq("selected identity:"+j,H.ident(a),e.successor);
  eq("complete source selection:"+j,c.selected[j],{original:e.original,successor:e.successor,site_count:e.spans.length});
  eq("independent line replacement:"+j,replaceCore(b),a);
  eq("old by_contra count:"+j,(P.mask(b).match(/\bby_contra\b/g)||[]).length,e.spans.length);
  eq("selected unsupported by_contra count:"+j,(P.mask(a).match(/\bby_contra\b/g)||[]).length,0);
  let forward=b,backward=a;
  for(const [k,s]of [...e.spans].entries()){
   eq("before slice:"+j+":"+k,b.slice(s.offset_before,s.offset_before+s.before.length),s.before);
   eq("after slice:"+j+":"+k,a.slice(s.offset_after,s.offset_after+s.after.length),s.after);
   eq("recorded line:"+j+":"+k,b.slice(0,s.offset_before).split("\n").length,s.before_line);
   eq("same named negation:"+j+":"+k,s.after,s.before.replace(/^(\s*)by_contra (\w+)$/,(_,w,n)=>w+"apply Classical.byContradiction\n"+w+"intro "+n));
   if(k)ok("nonoverlap original:"+j+":"+k,e.spans[k-1].offset_before+e.spans[k-1].before.length<=s.offset_before);
  }
  for(const s of [...e.spans].reverse())forward=forward.slice(0,s.offset_before)+s.after+forward.slice(s.offset_before+s.before.length);
  for(const s of [...e.spans].reverse())backward=backward.slice(0,s.offset_after)+s.before+backward.slice(s.offset_after+s.after.length);
  eq("whole forward:"+j,forward,a);eq("whole inverse:"+j,backward,b);
  for(const kind of ["import","open","namespace","end","set_option","#print axioms"])
   eq("unchanged control line:"+j+":"+kind,a.split("\n").filter(s=>s===kind||s.startsWith(kind+" ")),b.split("\n").filter(s=>s===kind||s.startsWith(kind+" ")));
  const ds0=clean(b),ds1=clean(a);eq("same declaration order:"+j,ds1.map(d=>d.name),ds0.map(d=>d.name));
  eq("all declaration count:"+j,ds1.length,[14,29][j]);
  eq("all API count:"+j,api.entries[j].declarations.length,ds1.length);
  eq("API original pin:"+j,api.entries[j].original,e.original);eq("API selected pin:"+j,api.entries[j].selected,e.successor);
  for(let k=0;k<ds1.length;k++){
   const old=ds0[k],d=ds1[k],r=api.entries[j].declarations[k],u=api.entries[j].unchanged_header_type_comparisons[k];
   eq("full unchanged public/private contract:"+j+":"+d.name,[d.name,d.kind,d.private,d.header,d.binders,d.type,d.args,d.arity,d.qualified],[old.name,old.kind,old.private,old.header,old.binders,old.type,old.args,old.arity,old.qualified]);
   eq("independent full API:"+j+":"+d.name,[d.name,d.kind,d.header,d.binders,d.type,d.args,d.arity,d.qualified,d.namespace,d.body,d.declaration],[r.name,r.kind,r.header,r.binders,r.type,r.args,r.arity,r.qualified,r.namespace,r.body,r.declaration]);
   eq("API selected owner:"+j+":"+d.name,r.owner,e.successor.git_blob);
   eq("API exact source offset:"+j+":"+d.name,a.slice(r.offset,r.offset+r.declaration.length),r.declaration);
   eq("API exact unchanged comparison:"+j+":"+d.name,u,{name:d.name,header:d.header,type:d.type,args:d.args,unchanged:true});
   if(d.kind==="def"){eq("entire definition unchanged:"+j+":"+d.name,d.declaration,old.declaration);allDefs.push(d.qualified);}
   else if(d.body!==old.body){eq("entire changed proof only core:"+j+":"+d.name,d.body,replaceCore(old.body));changedOwners.push(d.qualified);}
   else eq("unchanged theorem body:"+j+":"+d.name,d.body,old.body);
   if(!d.private)allPublic.push(d);
  }
  ok("no introduced sorry/axiom/admit:"+j,!/^(?:axiom|opaque)\b|\b(?:sorry|admit|native_decide)\b/m.test(P.mask(a)));
  for(const f of sites.filter(s=>s.file===j)){
   const s=e.spans[f.site-1],bLines=b.split("\n"),aLines=a.split("\n");
   eq("site source pin:"+j+":"+f.site,f.source_before,e.original);eq("site successor pin:"+j+":"+f.site,f.source_after,e.successor);
   eq("site same name:"+j+":"+f.site,f.name,s.name);
   eq("site unchanged old span:"+j+":"+f.site,f.old_span,s.before);eq("site selected replacement:"+j+":"+f.site,f.new_span,s.after);
   eq("site original positive goal context:"+j+":"+f.site,bLines[s.before_line-2],f.preceding);
   eq("site positive goal classification:"+j+":"+f.site,f.original_goal_kind,"POSITIVE_PROPOSITION");
   eq("site negated goal name/type:"+j+":"+f.site,f.introduced_hypothesis,"¬ ("+f.goal+")");
   const owner=ds0.find(d=>d.name===f.owner),start=b.indexOf(owner.declaration);
   ok("site inside original theorem proof:"+j+":"+f.site,start>=0&&s.offset_before>start+owner.header.length&&s.offset_before<start+owner.declaration.length);
   eq("site full owner header:"+j+":"+f.site,f.whole_owner_header,owner.header);
   if(f.enclosing_statement)ok("site explicit equality direction:"+j+":"+f.site,owner.body.includes(f.enclosing_statement));
   const ln=a.slice(0,s.offset_after).split("\n").length;eq("site selected line:"+j+":"+f.site,f.after_line,ln);
   eq("site literal original context:"+j+":"+f.site,f.before_context,bLines.slice(Math.max(0,s.before_line-9),s.before_line+13).join("\n"));
   eq("site literal selected context:"+j+":"+f.site,f.after_context,aLines.slice(Math.max(0,ln-9),ln+14).join("\n"));
  }
 }
 eq("all complete headers",api.selected_declaration_count,43);
 eq("unchanged full definitions",allDefs.length,9);eq("changed theorem owners",changedOwners.length,8);
 eq("public contract inventory",[allPublic.length,allPublic.reduce((s,d)=>s+d.arity,0),allPublic.filter(d=>d.kind==="def").length],[10,117,5]);
 const full=A(I.oldFull.body,P),pub=A(I.oldPublic.body,P);
 eq("existing full assertions and binders",[full.length,full.reduce((s,b)=>s+b.args.length,0)],[285,2273]);
 eq("existing public assertions and binders",[pub.length,pub.reduce((s,b)=>s+b.args.length,0)],[2,26]);
 for(const d of allPublic){
  const hits=full.filter(b=>b.query===d.qualified);eq("existing full query unique:"+d.name,hits.length,1);if(hits.length!==1)continue;
  const b=hits[0];eq("full audit complete binders:"+d.name,b.binders,d.binders);eq("full audit argument inventory:"+d.name,b.args,d.args);
  const expected=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n    ("+d.body+")":d.type;
  eq("full audit exact entire result/body:"+d.name,b.type,expected);
  eq("full audit exact proof:"+d.name,b.proof,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));
  ok("full audit own namespace before assertion:"+d.name,b.opens.includes(d.namespace));
 }
 const author=Function(I.authorChecker.body)()(Object.fromEntries(["inverse","api","foundation","externalLog","externalSource","before0","after0","before1","after1"].map(k=>[k,I[k]])));
 eq("saved author comparisons",[author.total,author.passed,author.failed.length],[767,767,0]);
 eq("saved author report byte exact",JSON.stringify(author,null,2)+"\n",I.authorChecks.body);
 const oldReport=JSON.parse(I.initialChecks.body),hist=JSON.parse(I.observer.body);
 eq("preserved author observer result",[oldReport.total,oldReport.passed,oldReport.failed.length],[767,766,1]);
 eq("preserved author observer only mismatch",oldReport.failed.map(f=>[f.name,f.actual,f.expected]),[["external failed line29","by_contra small","by_contra h"]]);
 eq("observer narrow engine correction",I.initialChecker.body.replace(hist.correction.before,hist.correction.after),I.authorChecker.body);
 eq("observer candidate source unchanged",hist.candidate_source_changes_after_check,0);
 for(const [k,v]of Object.entries(inv.execution))eq("zero execution:"+k,v,0);
 return{schema:"p196.agent390.root14-core-amendment.peer-checks.v1",status:"SOURCE_DATA_ONLY_NOT_ELABORATION",total:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),checks:rows,scope:{files:2,sites:14,headers:43,definition_bodies:9,public_contracts:10,author_reproduced:767}};
}
return reviewRootFourteen;