function checkRemainingParents(I){
 const H=Function(I.hash.body)(),P=Function(I.parser.body)();
 const rows=[],short=v=>{const t=typeof v==="string"?v:JSON.stringify(v);return t&&t.length>160?{identity:H.ident(t)}:v;};
 const eq=(name,a,b)=>rows.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:short(a),expected:short(b)});
 const ok=(name,x)=>eq(name,Boolean(x),true);
 const norm=b=>b.replace(/^([ \t]*)by_contra ([A-Za-z_][A-Za-z_0-9']*)[ \t]*$/gm,(_,w,n)=>w+"apply Classical.byContradiction\n"+w+"intro "+n);
 const decls=b=>P.scan(b).map(d=>{const z=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return{...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};});
 const expected=[
 ["mixed","03f040df1cae2d69c3e3651199611d8b32353c48",4,["p j ≤ 8","returnIndex = j","g j = 0","g j < 10"]],
 ["three","e70b94efd6672fa9068bad0f5cc651fd6ba57f0a",1,["returnIndex = j"]],
 ["outer_eight","f057fc3938faad8d1ce0371e23dd5027431f888c",1,["8 < J"]],
 ["forced_exit","3c7b891f85ea1a0c2d4547058d66c7ce246e7eeb",1,["k ≤ 5"]],
 ["u18_refine","37dadf6a3295d8734e4944aa76cfbdafc55f0989",1,["10 ≤ q 6"]],
 ["u17_short","05d500423340c4792ce4a8802e50f8258553fa42",3,["x = 9","k = 4","k ≤ 5"]],
 ["a6_short","4484942aaa56cb457fcd4429ef3d8a8affcbc233",8,["x = 9","u ≤ 14","10 ≤ x","10 ≤ q","10 ≤ e","9 < L","k = 4","k ≤ 5"]],
 ["intersection","68703f0bedc0abf09dfd71524dd67018dc0f321a",2,["carry h (P - 7) = 1","2 ≤ g 5"]],
 ["seventh_return","d0fc196ffc067744ae2521f1f2be22cb6f69d059",3,["g 7 = 9","carry g (P - 7) = 1","returnIndex = 7"]],
 ["high_following","f14e64269076a382069143ad619cff47b19757b9",3,["h j = 9","returnIndex = j","8 ≤ g j"]]
 ];
 for(const [k,r]of Object.entries(I))eq("whole input identity:"+k,H.ident(r.body),r.identity);
 const inv=JSON.parse(I.inverse.body),api=JSON.parse(I.api.body),sites=JSON.parse(I.sites.body),sel=JSON.parse(I.selection.body);
 eq("selected file count",sel.entries.length,10);eq("inverse file count",inv.edits.length,10);eq("API file count",api.entries.length,10);
 eq("exact assigned order",sel.entries.map(e=>e.key),expected.map(e=>e[0]));
 eq("site inventory count",sites.total_sites,27);eq("positive inventory count",sites.positive_goals,27);
 eq("negative goals",sites.negative_goals,0);eq("ambiguous goals",sites.ambiguous_sites,[]);
 eq("actual external unknown tactic",I.externalLog.body.includes(":29:3: error: unknown tactic"),true);
 eq("actual external failed line",I.externalSource.body.split("\n")[28].trim(),"by_contra small");
 eq("established Foundation import",I.foundation.body.split("\n")[0],"import Std");
 eq("established core proof term uses",(P.mask(I.foundation.body).match(/\bapply Classical\.byContradiction\b/g)||[]).length,4);
 let headerCount=0,defCount=0,changedProofs=0,unchangedProofs=0,pubCount=0,pubArgs=0,pubDefs=0,totalSites=0;
 for(let index=0;index<expected.length;index++){
  const [key,sha,count,goals]=expected[index],old=I["old_"+key],fresh=I["new_"+key],e=inv.edits[index],a=api.entries[index],s=sel.entries[index],sp=sites.scope[index],b=old.body,n=fresh.body;
  eq("assigned original pin:"+key,old.identity.git_blob,sha);
  eq("old inverse identity:"+key,e.original,old.identity);eq("selected inverse identity:"+key,e.selected,fresh.identity);
  eq("same current key:"+key,[e.key,a.key,s.key,sp.key],[key,key,key,key]);
  eq("all selected source joins:"+key,[a.selected,s.selected,sp.source_after],[fresh.identity,fresh.identity,fresh.identity]);
  eq("all original source joins:"+key,[a.original,s.original,sp.source_before],[old.identity,old.identity,old.identity]);
  eq("known site count:"+key,e.spans.length,count);eq("current site count:"+key,s.proof_only_replacements,count);
  eq("original actual site count:"+key,(P.mask(b).match(/\bby_contra\b/g)||[]).length,count);
  eq("selected unsupported sites:"+key,(P.mask(n).match(/\bby_contra\b/g)||[]).length,0);
  eq("all line replacements only:"+key,norm(b),n);
  eq("core line increment:"+key,(P.mask(n).match(/\bapply Classical\.byContradiction\b/g)||[]).length-(P.mask(b).match(/\bapply Classical\.byContradiction\b/g)||[]).length,count);
  let f=b,r=n;
  for(const t of [...e.spans].reverse()){
   eq("exact original span:"+key+":"+t.before_line,b.slice(t.offset_before,t.offset_before+t.before.length),t.before);
   eq("exact selected span:"+key+":"+t.before_line,n.slice(t.offset_after,t.offset_after+t.after.length),t.after);
   f=f.slice(0,t.offset_before)+t.after+f.slice(t.offset_before+t.before.length);
   r=r.slice(0,t.offset_after)+t.before+r.slice(t.offset_after+t.after.length);
  }
  eq("whole forward:"+key,f,n);eq("whole inverse:"+key,r,b);
  const d0=decls(b),d1=decls(n);
  eq("same full declaration names:"+key,d1.map(d=>d.name),d0.map(d=>d.name));
  eq("complete API declaration count:"+key,a.declarations.length,d1.length);
  eq("complete preserved API header count:"+key,a.unchanged_full_headers.length,d1.length);
  for(let z=0;z<d1.length;z++){
   const before=d0[z],after=d1[z],record=a.declarations[z],full=a.unchanged_full_headers[z];
   eq("all unchanged contract fields:"+key+":"+after.name,[after.name,after.kind,after.private,after.qualified,after.header,after.binders,after.type,after.args,after.arity],[before.name,before.kind,before.private,before.qualified,before.header,before.binders,before.type,before.args,before.arity]);
   eq("full selected API declaration:"+key+":"+after.name,record,{...after,owner:fresh.identity.git_blob,offset:n.indexOf(after.declaration)});
   eq("preserved whole API header:"+key+":"+after.name,full,{name:before.name,header:before.header,binders:before.binders,type:before.type,args:before.args,arity:before.arity,definition_body:before.kind==="def"?before.body:undefined});
   if(after.kind==="def"){eq("entire definition literal:"+key+":"+after.name,after.declaration,before.declaration);defCount++;}
   else if(before.body!==after.body){eq("changed proof exact core delta:"+key+":"+after.name,after.body,norm(before.body));changedProofs++;}
   else{eq("unchanged other proof:"+key+":"+after.name,after.body,before.body);unchangedProofs++;}
   headerCount++;
   if(!after.private){pubCount++;pubArgs+=after.arity;if(after.kind==="def")pubDefs++;}
  }
  eq("public count preserved:"+key,a.public_counts,[d1.filter(d=>!d.private).length,d1.filter(d=>!d.private).reduce((x,d)=>x+d.arity,0),d1.filter(d=>!d.private&&d.kind==="def").length]);
  eq("current public count preserved:"+key,s.public_counts,a.public_counts);
  for(const token of ["import","open","namespace","end","set_option","#print axioms","#check"])
   eq("unchanged source control:"+key+":"+token,n.split("\n").filter(l=>l===token||l.startsWith(token+" ")),b.split("\n").filter(l=>l===token||l.startsWith(token+" ")));
  const qs=[...n.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  eq("API exact source queries:"+key,a.source_queries,qs);
  eq("exact current imports:"+key,s.imports,[...n.matchAll(/^import (.+)$/gm)].map(m=>m[1]));
  eq("same logical module:"+key,s.module,"P196."+d1[0].namespace);
  eq("same module path:"+key,s.path,s.module.replaceAll(".","/")+".lean");
  const changedMap=new Map(sel.entries.map(x=>[x.module,x.selected]));
  eq("changed internal import joins:"+key,s.changed_internal_import_bindings,s.imports.filter(m=>changedMap.has(m)).map(m=>({module:m,selected:changedMap.get(m)})));
  eq("audit source unchanged marker:"+key,s.audit_source_changed,false);
  ok("no unsafe placeholder introduced:"+key,!/\b(?:sorry|admit|native_decide)\b|^(?:axiom|opaque)\b/m.test(P.mask(n)));
  for(let z=0;z<count;z++){
   const t=e.spans[z],st=sp.sites[z],owner=d0.find(d=>d.name===st.owner),line=b.slice(0,t.offset_before).split("\n").length,nline=n.slice(0,t.offset_after).split("\n").length;
   eq("goal exactly inspected:"+key+":"+z,[t.goal,st.goal],[goals[z],goals[z]]);
   eq("positive goal kind:"+key+":"+z,[t.goal_kind,st.goal_kind],["POSITIVE_PROPOSITION","POSITIVE_PROPOSITION"]);
   eq("same negated goal:"+key+":"+z,[t.introduced_hypothesis,st.introduced_hypothesis],["¬ ("+goals[z]+")","¬ ("+goals[z]+")"]);
   eq("same original local name:"+key+":"+z,t.name,st.name);
   eq("replacement exact local name:"+key+":"+z,t.after,st.indent+"apply Classical.byContradiction\n"+st.indent+"intro "+st.name);
   eq("site current body:"+key+":"+z,st.selected_span,t.after);
   eq("original source line:"+key+":"+z,line,t.before_line);
   eq("old contextual preceding line:"+key+":"+z,st.preceding,b.split("\n")[line-2]);
   eq("selected source line:"+key+":"+z,nline,st.selected_line);
   eq("entire original owner header:"+key+":"+z,st.owner_header,owner.header);
   const start=b.indexOf(owner.declaration);
   ok("site inside proof not header:"+key+":"+z,t.offset_before>=start+owner.header.length&&t.offset_before<start+owner.declaration.length);
   const expectedContext=b.split("\n").slice(Math.max(0,line-11),line+12).map((l,k)=>String(Math.max(1,line-10)+k)+": "+l).join("\n");
   eq("complete original site context:"+key+":"+z,st.context,expectedContext);
   eq("complete selected site context:"+key+":"+z,st.selected_context,n.split("\n").slice(Math.max(0,nline-11),nline+13).join("\n"));
   if(z)ok("nonoverlapping source spans:"+key+":"+z,e.spans[z-1].offset_before+e.spans[z-1].before.length<=t.offset_before);
   totalSites++;
  }
 }
 eq("total exact proof entries",totalSites,27);
 eq("all source headers",headerCount,122);eq("all full definitions",defCount,39);
 eq("full API count metadata",[api.complete_declaration_count,api.complete_definition_count],[headerCount,defCount]);
 eq("all public API inventory",[pubCount,pubArgs,pubDefs],[44,396,29]);
 eq("public API metadata",api.public_counts,[pubCount,pubArgs,pubDefs]);
 eq("audit files changed",api.existing_audit_files_changed,0);
 eq("all originals retained",sel.prior_sources_retained,true);
 eq("no broader cone-clean claim",sel.broader_cone_clean,false);
 eq("earlier nine remain unexamined",sel.nine_earlier_uncached_sources,"UNEXAMINED; no guessed source selection");
 eq("no new admissions",sel.native_admissions,0);
 for(const[k,v]of Object.entries(inv.execution))eq("zero execution:"+k,v,0);
 return{schema:"p196.agent390.remaining-parent-core-amendment.checks.v1",status:"SOURCE_TEXT_DATA_ONLY_NOT_ELABORATION",total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),checks:rows,counts:{files:10,sites:totalSites,headers:headerCount,definition_bodies:defCount,changed_proofs:changedProofs,unchanged_other_proofs:unchangedProofs,public:[pubCount,pubArgs,pubDefs]}};
}
return checkRemainingParents;