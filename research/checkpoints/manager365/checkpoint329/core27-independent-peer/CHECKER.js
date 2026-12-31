"use strict";
function reviewAmendment(input,H,S,P){
 const rows=[],repr=x=>{const s=typeof x==="string"?x:JSON.stringify(x);return typeof s==="string"&&s.length>240?{identity:H.ident(s)}:x;};
 const eq=(name,a,b)=>rows.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:repr(a),expected:repr(b)});
 const ok=(name,b)=>eq(name,Boolean(b),true);
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const scan=s=>S.scan(s).map(d=>({...d,declaration:clean(d.declaration),body:clean(d.body)}));
 const fields=d=>({name:d.name,qualified:d.qualified,namespace:d.namespace,kind:d.kind,private:d.private,header:d.header,binders:d.binders,args:d.args,arity:d.arity,type:d.type});
 const replace=s=>s.replace(/^([ \t]*)by_contra ([A-Za-z_][A-Za-z_0-9']*)[ \t]*$/gm,(_,indent,name)=>indent+"apply Classical.byContradiction\n"+indent+"intro "+name);
 const A=input.authorInputs,selection=JSON.parse(A.selection.body),inv=JSON.parse(A.inverse.body),api=JSON.parse(A.api.body),authorSites=JSON.parse(A.sites.body);
 const expected=[["mixed","03f040df1cae2d69c3e3651199611d8b32353c48",4],["three","e70b94efd6672fa9068bad0f5cc651fd6ba57f0a",1],["outer_eight","f057fc3938faad8d1ce0371e23dd5027431f888c",1],["forced_exit","3c7b891f85ea1a0c2d4547058d66c7ce246e7eeb",1],["u18_refine","37dadf6a3295d8734e4944aa76cfbdafc55f0989",1],["u17_short","05d500423340c4792ce4a8802e50f8258553fa42",3],["a6_short","4484942aaa56cb457fcd4429ef3d8a8affcbc233",8],["intersection","68703f0bedc0abf09dfd71524dd67018dc0f321a",2],["seventh_return","d0fc196ffc067744ae2521f1f2be22cb6f69d059",3],["high_following","f14e64269076a382069143ad619cff47b19757b9",3]];
 for(const[k,r]of Object.entries(A))eq("input identity "+k,H.ident(r.body),r.identity);
 eq("selected assigned order",selection.entries.map(e=>[e.key,e.original.git_blob,e.proof_only_replacements]),expected);
 eq("complete identity",H.ident(input.complete.body),input.complete.identity);
 eq("receipt identity",H.ident(input.receipt.body),input.receipt.identity);
 const packet=JSON.parse(input.complete.body),receipt=JSON.parse(input.receipt.body);
 eq("receipt complete",receipt.complete,input.complete.identity);
 eq("complete record count",packet.records.length,21);
 eq("receipt record list",receipt.members,packet.records.map(({path,identity})=>({path,identity})));
 for(const r of packet.records)eq("carrier record "+r.path,H.ident(r.body),r.identity);
 eq("selection member binding",packet.records.find(r=>r.path==="CURRENT_SELECTION.json").body,A.selection.body);
 eq("API member binding",packet.records.find(r=>r.path==="FULL_API.json").body,A.api.body);
 eq("inverse member binding",packet.records.find(r=>r.path==="EXACT_INVERSE.json").body,A.inverse.body);
 const count={headers:0,defs:0,public:0,args:0,public_defs:0,changed_proofs:0,unchanged_proofs:0,sites:0};
 const knownMap=new Map(selection.entries.map(e=>[e.module,e.selected]));
 for(let z=0;z<expected.length;z++){
  const[key,pin,nSites]=expected[z],old=A["old_"+key],fresh=A["new_"+key],sel=selection.entries[z],delta=inv.edits[z],rec=api.entries[z],ownerSites=authorSites.scope[z];
  const a=old.body,b=fresh.body,ds0=scan(a),ds1=scan(b),matches=[...P.mask(a).matchAll(/^([ \t]*)by_contra ([A-Za-z_][A-Za-z_0-9']*)[ \t]*$/gm)],goals=input.goals.filter(g=>g.key===key);
  eq(key+" old pin",old.identity.git_blob,pin);
  eq(key+" all original joins",[sel.original,delta.original,rec.original,ownerSites.source_before],[old.identity,old.identity,old.identity,old.identity]);
  eq(key+" all selected joins",[sel.selected,delta.selected,rec.selected,ownerSites.source_after],[fresh.identity,fresh.identity,fresh.identity,fresh.identity]);
  eq(key+" full independent line transform",replace(a),b);
  eq(key+" source matches",matches.length,nSites);
  eq(key+" total token coverage",[...P.mask(a).matchAll(/\bby_contra\b/g)].length,nSites);
  eq(key+" selected by_contra tokens",[...P.mask(b).matchAll(/\bby_contra\b/g)].length,0);
  eq(key+" inverse spans",delta.spans.length,nSites);
  let forward=a,backward=b;
  for(const t of [...delta.spans].reverse()){
   eq(key+" original offset "+t.before_line,a.slice(t.offset_before,t.offset_before+t.before.length),t.before);
   eq(key+" selected offset "+t.before_line,b.slice(t.offset_after,t.offset_after+t.after.length),t.after);
   forward=forward.slice(0,t.offset_before)+t.after+forward.slice(t.offset_before+t.before.length);
   backward=backward.slice(0,t.offset_after)+t.before+backward.slice(t.offset_after+t.after.length);
  }
  eq(key+" whole forward",forward,b);eq(key+" whole reverse",backward,a);
  eq(key+" declaration inventory",ds1.map(d=>[d.name,d.kind,d.private]),ds0.map(d=>[d.name,d.kind,d.private]));
  eq(key+" API declaration inventory",rec.declarations.map(d=>[d.name,d.kind,d.private]),ds1.map(d=>[d.name,d.kind,d.private]));
  eq(key+" preservation header count",rec.unchanged_full_headers.length,ds0.length);
  for(let d=0;d<ds0.length;d++){
   const before=ds0[d],after=ds1[d],record=rec.declarations[d],prefix=key+"."+after.name;
   eq(prefix+" literal header",after.header,before.header);
   eq(prefix+" binders/type/arity",fields(after),fields(before));
   eq(prefix+" full selected API",fields(record),fields(after));
   eq(prefix+" API body",record.body,after.body);
   eq(prefix+" API whole declaration",record.declaration,after.declaration);
   eq(prefix+" API offset",[record.owner,record.offset],[fresh.identity.git_blob,after.offset]);
   eq(prefix+" preserved contract record",rec.unchanged_full_headers[d],{name:before.name,header:before.header,binders:before.binders,type:before.type,args:before.args,arity:before.arity,definition_body:before.kind==="def"?before.body:undefined});
   if(after.kind==="def"){eq(prefix+" full definition literal",after.declaration,before.declaration);count.defs++;}
   else {eq(prefix+" only permitted proof transform",after.body,replace(before.body));if(after.body===before.body)count.unchanged_proofs++;else count.changed_proofs++;}
   count.headers++;
   if(!after.private){count.public++;count.args+=after.arity;if(after.kind==="def")count.public_defs++;}
  }
  for(const prefix of ["import ","open ","namespace ","end ","set_option ","#print axioms ","#check "])eq(key+" unchanged "+prefix,b.split("\n").filter(l=>l.startsWith(prefix)),a.split("\n").filter(l=>l.startsWith(prefix)));
  eq(key+" import metadata",sel.imports,[...b.matchAll(/^import (.+)$/gm)].map(m=>m[1]));
  eq(key+" exact internal import joins",sel.changed_internal_import_bindings,sel.imports.filter(m=>knownMap.has(m)).map(m=>({module:m,selected:knownMap.get(m)})));
  eq(key+" module and path",[sel.module,sel.path],["P196."+ds1[0].namespace,("P196."+ds1[0].namespace).replaceAll(".","/")+".lean"]);
  eq(key+" source axiom queries",rec.source_queries,[...b.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]));
  eq(key+" public counts",sel.public_counts,[ds1.filter(d=>!d.private).length,ds1.filter(d=>!d.private).reduce((n,d)=>n+d.arity,0),ds1.filter(d=>!d.private&&d.kind==="def").length]);
  ok(key+" no forbidden additions",!/\b(?:sorry|admit|native_decide)\b|^(?:axiom|opaque)\b/m.test(P.mask(b)));
  for(let p=0;p<nSites;p++){
   const m=matches[p],g=goals[p],t=delta.spans[p],st=ownerSites.sites[p],owner=ds0.find(d=>m.index>=d.offset&&m.index<d.end),line=a.slice(0,m.index).split("\n").length;
   eq(key+" site "+p+" exact scanned position",[g.source,g.offset_utf16,g.line,g.owner],[pin,m.index,line,owner.qualified]);
   eq(key+" site "+p+" exact name/indent",[g.local_name,g.indent],[m[2],m[1]]);
   eq(key+" site "+p+" exact entry replacement",[t.before,t.after],[g.original_line,g.selected_entry]);
   eq(key+" site "+p+" goal independent/author",[t.goal,st.goal],[g.goal,g.goal]);
   eq(key+" site "+p+" negation",[t.introduced_hypothesis,st.introduced_hypothesis],[g.negative_hypothesis,g.negative_hypothesis]);
   eq(key+" site "+p+" positive polarity",[t.goal_kind,st.goal_kind,g.polarity],["POSITIVE_PROPOSITION","POSITIVE_PROPOSITION","POSITIVE_PROPOSITION"]);
   ok(key+" site "+p+" positive Nat expression",!/[¬→↔]/.test(g.goal)&&/[=≤<]/.test(g.goal));
   ok(key+" site "+p+" inside proof",m.index>owner.offset+owner.header.length&&m.index<owner.end);
   eq(key+" site "+p+" context exact",st.context,a.split("\n").slice(Math.max(0,line-11),line+12).map((l,i)=>String(Math.max(1,line-10)+i)+": "+l).join("\n"));
   if(p)ok(key+" site "+p+" nonoverlap",delta.spans[p-1].offset_before+delta.spans[p-1].before.length<=t.offset_before);
   count.sites++;
  }
 }
 eq("total independent counts",count,{headers:122,defs:39,public:44,args:396,public_defs:29,changed_proofs:20,unchanged_proofs:63,sites:27});
 eq("full own API counts",[api.complete_declaration_count,api.complete_definition_count,api.public_counts],[122,39,[44,396,29]]);
 eq("external audits unchanged metadata",api.existing_audit_files_changed,0);
 eq("Foundation Std import",A.foundation.body.split("\n")[0],"import Std");
 eq("Foundation core precedents",[...P.mask(A.foundation.body).matchAll(/\bapply Classical\.byContradiction\b/g)].length,4);
 ok("official core exact signature",input.classical.body.includes("theorem byContradiction {p : Prop} (h : ¬p → False) : p :="));
 eq("official core identity",H.ident(input.classical.body),input.classical.identity);
 eq("external source observed line",A.externalSource.body.split("\n")[28].trim(),"by_contra small");
 ok("external log unknown tactic",A.externalLog.body.includes(":29:3: error: unknown tactic"));
 eq("author replay byte exact",input.authorReproduction.report_byte_exact,true);
 eq("author replay 1298",[input.authorReproduction.total,input.authorReproduction.passed],[1298,1298]);
 eq("no whole cone claim",selection.broader_cone_clean,false);
 eq("no native admission",selection.native_admissions,0);
 return{schema:"p196.agent295.remaining27-independent-checks.v1",status:"SOURCE_TEXT_DATA_ONLY_NOT_LEAN_ELABORATION",total:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),counts:count,rows,native:0};
}
return reviewAmendment;