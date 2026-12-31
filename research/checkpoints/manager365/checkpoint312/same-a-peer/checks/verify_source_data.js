"use strict";
return function verify(records, H) {
 const m=new Map(records.map(r=>[r.path,r]));
 const B=p=>{if(!m.has(p))throw Error("Missing "+p);return m.get(p).body;};
 const checks=[];const c=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
 const scan=s=>P.scan(s).map(d=>{const z=P.mask(d.declaration),e=z.trimEnd().length,decl=d.declaration.slice(0,e).trimEnd();return {...d,declaration:decl,body:decl.slice(P.top(decl,":=")+2).trim()};});
 const pubPath="sources/P196/Direct196Nongrowth/TwoEntryTenAcceptedPrefixCore.lean";
 const actPath="sources/P196/Direct196Nongrowth/TwoEntryActualTenAcceptedPrefix.lean";
 const raw=B(pubPath),actual=B(actPath),parent=B("references/TwoEntryActualTenBoundaryTransport.lean");
 const supplier=B("references/Actual196FourteenSourceEighteenZeroReturn.lean"),unique=B("references/PalindromeBridge.lean");
 const full=B("audits/FULL_PUBLIC_IMPORTED_182_1345.lean"),pubAudit=B("audits/FULL_PUBLIC_6_42.lean"),extra=B("audits/ADDITIONAL_IMPORTED_4_31.lean"),parentAudit=B("review-inputs/Parent_FULL_AUDIT.lean");
 const api=JSON.parse(B("FULL_API.json")),inv=JSON.parse(B("EXACT_ADDITIVE_INVERSE.json")),dep=JSON.parse(B("DEPENDENCY_DELTA.json"));
 const rd=scan(raw),ad=scan(actual),pd=scan(parent),sd=scan(supplier),ud=scan(unique);
 const publicDs=[...rd,...ad],oldCore=B("review-inputs/5c7d_core.lean"),originalCore=B("review-inputs/1651_core.lean");
 for(const r of records)c("whole identity "+r.path,eq(H.ident(r.body),r.identity));
 c("two core theorems",rd.length===2&&rd.every(x=>x.kind==="theorem"&&!x.private));
 c("four Actual declarations",ad.length===4&&ad.filter(x=>x.kind==="def").length===2&&ad.every(x=>!x.private));
 c("six public declarations",publicDs.length===6);c("42 explicit public inputs",publicDs.reduce((n,d)=>n+d.arity,0)===42);
 function auditText(d){const call=d.qualified+(d.args.length?" "+d.args.join(" "):"");return(d.kind==="def"?"example"+(d.binders?" "+d.binders:"")+" :\n    "+call+" ↔\n    ("+d.body+") := by\n  exact Iff.rfl":d.header.replace(/^theorem\s+[A-Za-z_][A-Za-z_0-9']*/,"example")+" := by\n  exact "+call)+"\n\n#print axioms "+d.qualified;}
 const queries=s=>[...s.matchAll(/^#print axioms ([^\n]+)$/gm)].map(x=>x[1].trim());
 for(const d of publicDs){
  const a=api.public.find(x=>x.qualified===d.qualified),s=d.namespace.endsWith("TwoEntryTenAcceptedPrefixCore")?raw:actual;
  c(d.name+" exact header",a&&a.header===d.header);
  c(d.name+" exact result",a&&a.type===d.type);
  c(d.name+" exact body",a&&a.body===d.body);
  c(d.name+" complete declaration",a&&s.slice(a.offset,a.offset+a.declaration.length)===d.declaration&&a.declaration===d.declaration);
  c(d.name+" ordered binders",a&&a.binders===d.binders&&eq(a.args,d.args)&&a.arity===d.arity);
  c(d.name+" source owner",a&&eq(a.owner,H.ident(s)));
  c(d.name+" complete public assertion",pubAudit.includes(auditText(d)));
  c(d.name+" complete combined assertion",full.includes(auditText(d)));
  c(d.name+" one exact query",queries(full).filter(x=>x===d.qualified).length===1);
 }
 for(const a of api.additional_imported){
  const d=sd.find(x=>x.qualified===a.qualified);
  c(a.name+" exact header",d&&d.header===a.header);
  c(a.name+" exact body",d&&d.body===a.body);
  c(a.name+" exact full type",d&&d.type===a.type);
  c(a.name+" ordered inputs",d&&d.binders===a.binders&&eq(d.args,a.args)&&d.arity===a.arity);
  c(a.name+" exact source owner",eq(a.owner,H.ident(supplier)));
  c(a.name+" literal added assertion",d&&extra.includes(auditText(d)));
  c(a.name+" literal combined assertion",d&&full.includes(auditText(d)));
 }
 const un=ud.find(x=>x.name==="canonical_unique"),ua=api.canonical_unique;
 for(const k of ["header","binders","type","body","declaration"])c("canonical_unique exact "+k,un[k]===ua[k]);
 c("canonical_unique all seven binders",un.arity===7&&eq(un.args,ua.args));
 c("canonical_unique exact owner",eq(ua.owner,H.ident(unique)));
 const uAud=un.header.replace(/^theorem canonical_unique/,"example")+" := by\n  exact @"+un.qualified+" "+un.args.join(" ");
 c("canonical_unique full inherited imported call",parentAudit.includes(uAud)&&full.includes(uAud));
 const stripImports=s=>s.replace(/^(?:import [^\n]+\n)+/,"");
 c("full inherited audit body literal",full.includes(stripImports(parentAudit)));
 c("full new public audit body literal",full.includes(stripImports(pubAudit)));
 c("full additional imported audit body literal",full.includes(stripImports(extra)));
 const imps=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),allImps=imps(full);
 c("all old imports retained",imps(parentAudit).every(x=>allImps.includes(x)));
 c("no duplicate imports",allImps.length===new Set(allImps).size);
 c("own modules and supplier imported",[...imps(pubAudit),...imps(extra)].every(x=>allImps.includes(x)));
 const expectedQ=[...queries(parentAudit),...queries(pubAudit),...queries(extra)];
 c("182 exact ordered queries",queries(full).length===182&&eq(queries(full),expectedQ));
 c("182 unique queries",new Set(queries(full)).size===182);
 function countAudit(s){
  const marks=[...s.matchAll(/^example\b/gm)].map(x=>x.index);let arity=0,bodies=0,calls=0;
  for(let i=0;i<marks.length;i++){const chunk=s.slice(marks[i],i+1<marks.length?marks[i+1]:s.length),colon=P.top(chunk,":",7);if(colon<0)throw Error("Incomplete example");arity+=P.args(chunk.slice(7,colon).trim()).length;
   const stop=chunk.search(/^(?:#print axioms|open |set_option )/m),stmt=stop<0?chunk:chunk.slice(0,stop),z=P.mask(stmt),p=z.lastIndexOf(":= by"),proof=p<0?"":z.slice(p+5).trim();
   if(proof==="exact Iff.rfl"||proof==="exact rfl"||!proof.startsWith("exact "))bodies++;else calls++;
  }return{assertions:marks.length,arguments:arity,bodies,calls,queries:queries(s).length};
 }
 const auditCounts={inherited:countAudit(parentAudit),public:countAudit(pubAudit),additional:countAudit(extra),full:countAudit(full)};
 for(const [key,x]of Object.entries(auditCounts)){
  c(key+" exact declaration count",x.assertions===api.inventory[key].declarations);
  c(key+" exact input count",x.arguments===api.inventory[key].arguments);
  c(key+" exact full-body count",x.bodies===api.inventory[key].body);
  c(key+" query per declaration",x.queries===x.assertions);
 }
 const root=ad.find(x=>x.name==="retain_same_accepted_prefix"),oldRoot=pd.find(x=>x.name==="retain_same_ten_boundary"),enrich=ad.find(x=>x.name==="enrich_same_accepted_prefix");
 c("original nine header binders literal",root.binders===oldRoot.binders&&root.binders===api.unchanged_original_nine);
 c("original nine exact order",eq(root.args,["t","P","d","p","g","ht","old","fourth","start"]));
 c("parent supplier called once",(root.body.match(/retain_same_ten_boundary t P d p g ht old fourth start/g)||[]).length===1);
 c("parent result copied before destructure",root.body.includes("have selected := parent")&&root.body.indexOf("have selected := parent")<root.body.indexOf("rcases selected with"));
 c("pointwise history copied before destructure",enrich.body.includes("have retained := history")&&enrich.body.indexOf("have retained := history")<enrich.body.indexOf("rcases history with"));
 for(const [a,b,first,tail]of [
  ["TenBoundaryPhaseAt","TenAcceptedPrefixAt","TenBoundaryPhaseAt t W P w d p g ∧","\n          ∧ 8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12]"],
  ["ActualTenBoundaryHistory","ActualTenAcceptedPrefixHistory","ActualTenBoundaryHistory t P d p g ∧","\n    ∧ (columnSum w W 3 = 10 → TenAcceptedPrefixAt t W P w d p g)"]
 ]){
  const x=pd.find(d=>d.name===a),y=ad.find(d=>d.name===b);
  c(b+" exact whole parent first and literal extended body",y.body===first+"\n  "+x.body+tail);
 }
 function flat(s){s=s.trim();if(P.mask(s).trimStart().startsWith("∃")){const comma=P.top(s,",");return P.mask(s.slice(0,comma)).replace(/^\s*∃/,"").trim().split(/\s+/).map(name=>({kind:"witness",name})).concat(flat(s.slice(comma+1)));}const and=P.top(s,"∧");return and<0?[{kind:"field",type:s}]:[{kind:"field",type:s.slice(0,and).trim()},...flat(s.slice(and+1))];}
 const fieldJoins=[];
 for(const [oldName,d,copy,extras]of [
  ["TenBoundaryPhaseAt",enrich,"retained",["selected.1","selected.2"]],
  ["ActualTenBoundaryHistory",root,"parent",["enrich"]]
 ]){
  const pat=/rcases (?:history|selected) with\s*⟨([\s\S]*?)⟩/.exec(d.body)[1].split(",").map(x=>x.trim()),fs=flat(pd.find(x=>x.name===oldName).body);
  const last=/exact ⟨([\s\S]*?)⟩\s*$/.exec(d.body)[1].split(",").map(x=>x.trim());
  c(oldName+" exact destructure count",pat.length===fs.length);
  c(oldName+" all fields reconstructed in order",eq(last,[copy,...pat,...extras]));
  for(let i=0;i<fs.length;i++)if(fs[i].kind==="witness")c(oldName+" SAME witness "+fs[i].name,pat[i]===fs[i].name);
  fieldJoins.push({owner:oldName,fields:fs.map((f,i)=>({binder:pat[i],...f}))});
 }
 c("true old width projection",enrich.body.includes("have lowerA : 7 ≤ L := joined.1")&&enrich.body.includes("have widthAM : L + 1 = M := ports.2.2.2.1"));
 c("SAME natural predecessor time",enrich.body.includes("have previousTime : (t - 8) - 1 = t - 9 := by omega")&&enrich.body.includes("simpa only [previousTime] using ha"));
 c("raw call uses existing r a",enrich.body.includes("(t - 8) M L r a (by omega) hr sameCanonical prefixR"));
 c("conditional existing q3 branch",root.body.includes("enrich_same_accepted_prefix t W P w d p g (boundary q10)"));
 const core=rd.find(x=>x.name==="same_actual_one_ten_predecessor"),fix=rd.find(x=>x.name==="displayed_kfive_control_not_actual");
 c("first provider exact SAME r call",core.body.includes("actual_one_ten_nine_growing_history t M 1 r hM (by decide) hr target"));
 c("second provider exact returned e call",core.body.includes("(t - 1) K 1 x y e hK (by decide) hx hy hxy he source"));
 c("canonical identity uses SAME he ha",core.body.includes("canonical_unique he ha"));
 c("both bounded digit applications",core.body.includes("rw [same.2 i hi, same.2 (K - 1 - i) (by omega), same.1]"));
 c("prefix equality transported in correct direction",core.body.includes("samePrefix.symm.trans fixed"));
 c("width8 is existing provider projection",core.body.includes("have wide : 8 ≤ K := selected.2.2.1"));
 c("source only two accepted-provider calls", (core.body.match(/actual_one_ten_nine_growing_history/g)||[]).length===1&&(core.body.match(/actual_ten_eighteen_to_fourteen/g)||[]).length===1);
 const fixture=B("references/TwoEntryKFiveTerminalPhysicalControl.lean");
 const listOf=s=>{const r=/\(\[([\d,\s]+)\]\s*: List Nat\)\.getD/.exec(s);if(!r)throw Error("No exact fixed list");return r[1].split(",").map(v=>Number(v.trim()));};
 const fixtureDef=scan(fixture).find(x=>x.name==="aWord"),aWord=listOf(fixtureDef.body),selectedList=listOf(fix.header);
 c("literal full56 profile retained",selectedList.length===56&&eq(selectedList,aWord));
 c("fixture hypothesis is paired-column equality",fix.header.includes("columnSum a 56 i =")&&fix.header.includes("Canonical (orbit 196 tau) a 56"));
 c("fixture contradiction uses valid z1 x0 y0 call",fix.body.includes("tau 56 1 0 0 a (by decide) (by decide) (by decide) (by decide)\n    (by decide) canonical rowPrefix"));
 c("fixture false equality is supplier first projection",fix.body.includes("have zeroOne : (0 : Nat) = 1 := impossible.1"));
 c("raw does not assert arbitrary physical impossibility",fix.binders.includes("Canonical (orbit 196 tau)"));
 function patch(text,spans,reverse=false){const ss=reverse?[...spans].reverse():spans;for(const p of ss){const a=reverse?p.after:p.before,b=reverse?p.before:p.after;if(text.split(a).length!==2)throw Error("Nonunique exact span");text=text.replace(a,b);}return text;}
 c("inverse complete original pointwise declaration",inv.construction.old_at===pd.find(d=>d.name==="TenBoundaryPhaseAt").declaration);
 c("inverse complete original Actual declaration",inv.construction.old_actual===pd.find(d=>d.name==="ActualTenBoundaryHistory").declaration);
 const tr=inv.explicit_width_transport;
 c("original width draft identity",eq(H.ident(originalCore),tr.old));
 c("explicit width rewrite whole forward",patch(originalCore,[tr])===oldCore);
 c("explicit width rewrite whole inverse",patch(oldCore,[tr],true)===originalCore);
 const rn=inv.reserved_token_correction;
 c("four reserved-identifier spans",rn.spans.length===4);
 c("reserved rename whole forward",patch(oldCore,rn.spans)===raw);
 c("reserved rename whole inverse",patch(raw,rn.spans,true)===oldCore);
 c("no remaining reserved prefix identifier",!(/\bprefix\b/.test(P.mask(raw))));
 c("same public proposition apart from binder label",scan(oldCore).every(o=>{const n=rd.find(x=>x.name===o.name);return n.header===o.header.replace(/\bprefix\b/g,"rowPrefix")&&n.type===o.type;}));
 for(let i=0;i<inv.audit_corrections.length;i++){const d=inv.audit_corrections[i],old=B(i===0?"review-inputs/Old_PUBLIC_AUDIT.lean":"review-inputs/Old_FULL_AUDIT.lean"),now=i===0?pubAudit:full;
  c("audit"+i+" old identity",eq(H.ident(old),d.original));
  c("audit"+i+" selected identity",eq(H.ident(now),d.selected));
  c("audit"+i+" whole forward",patch(old,d.spans)===now);c("audit"+i+" whole inverse",patch(now,d.spans,true)===old);
 }
 for(const add of inv.additions){c("exact additive source "+add.path,add.body===B(add.path)&&eq(add.identity,H.ident(add.body)));c("remove-only inverse "+add.path,add.inverse==="REMOVE_NEW_FILE_ONLY");}
 for(const id of inv.existing_sources_unchanged)c("existing original unchanged "+id.git_blob,records.some(r=>eq(r.identity,id)));
 c("Actual source byte-literal through reserved repair",H.ident(actual).git_blob==="052c8ddc668a9a402ea35d9222d69eb742f7504b");
 c("additional imported audit byte-literal",H.ident(extra).git_blob==="36673b6e980ef0e00dd37524bbfc34eaee7a2b40");
 for(const [path,s]of [[pubPath,raw],[actPath,actual]]){c("autoImplicit false "+path,/^set_option autoImplicit false$/m.test(s));c("Elab.async false "+path,/^set_option Elab.async false$/m.test(s));c("no new axiom/sorry/native_decide "+path,!/\b(?:sorry|admit|sorryAx|native_decide)\b|^axiom\b/m.test(P.mask(s)));c("projection namespace opened "+path,/^open .*SevenColumnProjection/m.test(s));}
 for(const node of dep.nodes.slice(0,2)){const s=node.module.endsWith("TwoEntryTenAcceptedPrefixCore")?raw:actual;c("direct import exact "+node.module,eq(node.imports,imps(s)));c("direct source exact "+node.module,eq(node.source,H.ident(s)));}
 c("four direct edges only",dep.new_direct_edges===4);
 const qual=JSON.parse(B("review-inputs/Root_SUPPLIER_QUALIFICATION.json")),strict=JSON.parse(B("review-inputs/ORIGINAL_SUPPLIER_STRICT.json")),log=B("review-inputs/ORIGINAL_SUPPLIER_AXIOMS.log");
 const authority=api.provider_authority,record=qual.original_historical_provider.record;
 c("original provider record literal",eq(authority.record,record));
 c("provider qualification source matches",eq(qual.provider.source,H.ident(supplier)));
 c("strict source matches",strict.source.blob===H.ident(supplier).git_blob&&strict.source.sha256===H.ident(supplier).sha256&&strict.source.bytes===H.ident(supplier).bytes);
 c("strict object matches existing provider",strict.object.blob===qual.provider.object.git_blob&&strict.object.sha256===qual.provider.object.sha256&&strict.object.bytes===qual.provider.object.bytes);
 c("historical strict exit0 warning-as-error",strict.exit_code===0&&strict.wall_timeout===false&&strict.command.includes("-DwarningAsError=true"));
 const orig=record.evidence.authority_join.original_record;
 c("historical two remaining gates",orig.stages.length===2&&orig.stages.every(s=>s.exit_code===0&&!s.wall_timeout));
 c("historical SAME object after gates",orig.same_object_after_replay_and_audit===true&&orig.object_pin.blob===strict.object.blob);
 for(const name of ["actual_one_ten_nine_growing_history","actual_ten_eighteen_to_fourteen"]){const f="Actual196FourteenSourceEighteenZeroReturn."+name;const found=[...log.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)].find(m=>m[1]===f);c(name+" original standard axioms",!!found&&eq(found[2].split(",").map(x=>x.trim()),["propext","Classical.choice","Quot.sound"]));c(name+" historical audited endpoint",orig.audited_public_theorems.includes(f));}
 c("historical authority no new full-type/native/adoption claim",record.origin==="HISTORICAL_RESEARCH_THREE_GATES_RESTORE_ONLY"&&authority.new_provider_actions===0&&authority.new_four_gate_claim===false&&authority.canonical_adoption_claim===false);
 return {schema:"p196.same-a.accepted-prefix.independent-checks.v1",status:checks.every(x=>x.pass)?"PASS_DATA_SOURCE_COMPARISONS":"FINDINGS",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,audit_counts:auditCounts,field_joins:fieldJoins,native:0,enumeration:0};
};