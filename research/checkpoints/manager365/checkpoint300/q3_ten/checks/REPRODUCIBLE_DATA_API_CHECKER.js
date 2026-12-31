// DATA/text inspection only. No native process, enumeration, or provider action.

const TEN_HELPERS = {"parser_functions":"function scanLean(text){\n let out=\"\",i=0,block=0,str=false;\n while(i<text.length){\n  if(block){if(text.slice(i,i+2)===\"/-\"){block++;i+=2;}else if(text.slice(i,i+2)===\"-/\"){block--;i+=2;}else{out+=text[i]===\"\\n\"?\"\\n\":\" \";i++;}continue;}\n  if(str){if(text[i]===\"\\\\\"&&i+1<text.length){out+=\"  \";i+=2;continue;}if(text[i]==='\"')str=false;out+=\" \";i++;continue;}\n  if(text.slice(i,i+2)===\"/-\"){block=1;out+=\"  \";i+=2;continue;}\n  if(text.slice(i,i+2)===\"--\"){while(i<text.length&&text[i]!==\"\\n\"){out+=\" \";i++;}continue;}\n  if(text[i]==='\"'){str=true;out+=\" \";i++;continue;}\n  out+=text[i++];\n }\n return out;\n}\nfunction binderArgs(binders){\n const s=scanLean(binders),ans=[];let i=0;\n while(i<s.length){\n  if(/\\s/.test(s[i])){i++;continue;}\n  if(!\"([{\".includes(s[i]))throw Error(\"unexpected binder \"+s.slice(i,i+40));\n  const start=i,stack=[s[i]];i++;let colon=-1;\n  while(i<s.length&&stack.length){const c=s[i];if(\"([{\".includes(c))stack.push(c);else if(\")]}\".includes(c)){const t=stack.pop();if(\"([{\".indexOf(t)!==\")]}\".indexOf(c))throw Error(\"mismatched binder\");}else if(c===\":\"&&stack.length===1&&colon<0)colon=i;i++;}\n  if(stack.length)throw Error(\"unterminated binder\");\n  if(colon<0)throw Error(\"binder without type\");\n  ans.push(...s.slice(start+1,colon).trim().split(/\\s+/));\n }\n return ans;\n}\nfunction balanced(s){\n s=scanLean(s);const stack=[];\n for(const c of s){if(\"([{\".includes(c))stack.push(c);else if(\")]}\".includes(c)){if(!stack.length||\"([{\".indexOf(stack.pop())!==\")]}\".indexOf(c))return false;}}\n return !stack.length;\n}\nfunction topAssign(s){\n const t=scanLean(s),stack=[];\n for(let i=0;i<t.length-1;i++){const c=t[i];if(\"([{\".includes(c))stack.push(c);else if(\")]}\".includes(c))stack.pop();else if(!stack.length&&t.slice(i,i+2)===\":=\")return i;}\n return -1;\n}\nfunction examples(audit){\n const starts=[...audit.matchAll(/^example\\b/gm)].map(m=>m.index);return starts.map((p,i)=>audit.slice(p,starts[i+1]??audit.length).trim());\n}","declaration_extractor":"function decl(s,n){\n const name=n.replace(/[.*+?^${}()|[\\]\\\\]/g,\"\\\\$&\");\n const m=new RegExp(\"^(?:private )?(?:protected )?(?:noncomputable )?(?:def|theorem|structure|abbrev|lemma) \"+name+\"(?=[\\\\s(:{])\",\"m\").exec(s);\n if(!m)return null;\n const tail=s.slice(m.index+m[0].length);\n const e=/\\n(?:private |protected |noncomputable )?(?:def|theorem|structure|abbrev|lemma) |\\n#print |\\nend(?:\\s|$)/.exec(tail);\n return s.slice(m.index,e?m.index+m[0].length+e.index:s.length).trim();\n}","api_helper":"\nfunction trimOwnerDecl(s,n){\n const d=decl(s,n); if(!d)throw Error(\"missing declaration \"+n);\n const e=d.indexOf(\"\\n\\n/--\"); return (e<0?d:d.slice(0,e)).trim();\n}\nfunction topColon(s){\n const t=scanLean(s),stack=[];\n for(let i=0;i<t.length;i++){const c=t[i];if(\"([{\".includes(c))stack.push(c);else if(\")]}\".includes(c))stack.pop();else if(!stack.length&&c===\":\"&&t[i+1]!==\"=\")return i;}\n return -1;\n}\nfunction apiDecl(s,n,owner,kindOverride){\n const d=trimOwnerDecl(s,n),start=s.indexOf(d);\n if(start<0)throw Error(\"nonliteral declaration \"+n);\n const ns=[...s.slice(0,start).matchAll(/^namespace\\s+([^\\n]+)$/gm)].at(-1)?.[1].trim()||\"\";\n const kind=kindOverride||(/^(?:private )?(\\w+)/.exec(d)?.[1]);\n let p=topAssign(d),header=p<0?d:d.slice(0,p).trim();\n if(kind===\"structure\")header=d.slice(0,d.indexOf(\" where\")).trim();\n if(n===\"carry\")header=\"def carry (q : Nat → Nat) : Nat → Nat\";\n const rest=header.replace(new RegExp(\"^(?:private )?(?:def|theorem|structure)\\\\s+\"+n+\"\\\\b\"),\"\").trim();\n const c=topColon(rest);if(c<0)throw Error(\"missing type colon \"+n);\n const binders=rest.slice(0,c).trim(),type=rest.slice(c+1).trim(),args=binderArgs(binders);\n const opens=[...s.matchAll(/^open .+$/gm)].map(m=>m[0]);\n return {name:n,qualified:ns+\".\"+n,namespace:ns,kind,header,binders,type,args,arity:args.length,\n  body:p<0?null:d.slice(p+2).trim(),declaration:d,owner,offset:start,opens:[...new Set(opens)]};\n}\nfunction publicExample(d){\n if(d.kind===\"theorem\")return d.header.replace(new RegExp(\"^theorem\\\\s+\"+d.name+\"\\\\b\"),\"example\")+\" := by\\n  exact \"+d.qualified+\" \"+d.args.join(\" \");\n const op=d.type===\"Prop\"?\"↔\":\"=\";\n return \"example \"+d.binders+\" :\\n    \"+d.qualified+\" \"+d.args.join(\" \")+\" \"+op+\"\\n    (\"+d.body+\") := by\\n  exact \"+(op===\"↔\"?\"Iff.rfl\":\"rfl\");\n}\n"};
function assembleTenInputs(map, records) {
 const api=JSON.parse(records[map.api.git_blob]), inverse=JSON.parse(records[map.inverse.git_blob]);
 const versions=Object.fromEntries(Object.entries(map.versions).map(([key,v])=>[key,{...v,body:records[v.identity.git_blob]}]));
 const owners=Object.fromEntries(map.owner_references.map(v=>[v.git_blob,{identity:v,body:records[v.git_blob]}]));
 const input={...TEN_HELPERS,versions,public:api.public,imported:api.imported,inverse,
  donor:{identity:inverse.donor.owner,helpers:inverse.donor.helpers,
    original_theorem:inverse.donor.original_theorem,theorem_derivation:inverse.donor.theorem_derivation},
  owner_references:map.owner_references};
 return {input,owners};
}


function runTenChecks(input, owners, H) {
 const checks=[];
 const check=(name,ok,detail=null)=>checks.push({name,pass:!!ok,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>s.replace(/\s+/g," ").trim();
 const checksFns=Function(input.parser_functions+";return {scanLean,binderArgs,balanced,topAssign};")();
 const decl=Function(input.declaration_extractor+";return decl;")();
 const A=Function("decl",input.parser_functions+";"+input.api_helper+";return {apiDecl,publicExample};")(decl);
 for(const [key,v] of Object.entries(input.versions)){
   check("identity:"+key,eq(H.ident(v.body),v.identity));
   if(key.includes("Audit")||key.includes("Combined"))check("balanced:"+key,checksFns.balanced(v.body));
 }
 for(const [sha,o] of Object.entries(owners))check("owner-whole-identity:"+sha,eq(H.ident(o.body),o.identity)&&o.identity.git_blob===sha);
 const full=input.versions.combined.body,pub=input.versions.publicCombined.body;
 for(const e of input.public){
   const src=e.owner.git_blob===input.versions.raw.identity.git_blob?input.versions.raw.body:input.versions.actual.body;
   const fresh=A.apiDecl(src,e.name,e.owner);
   check("public-literal-header:"+e.name,fresh.header===e.header);
   check("public-ordered-arguments:"+e.name,eq(fresh.args,e.args)&&e.arity===e.args.length);
   check("public-balanced:"+e.name,checksFns.balanced(e.header)&&(!e.body||checksFns.balanced(e.body)));
   check("public-query:"+e.name,full.includes("#print axioms "+e.qualified));
   if(e.kind==="theorem"){
     const stmt=e.header.replace(new RegExp("^theorem\\s+"+e.name+"\\b"),"example");
     check("public-full-type:"+e.name,pub.includes(stmt+" := by"));
     check("public-all-argument-call:"+e.name,pub.includes("exact "+e.qualified+" "+e.args.join(" ")));
   }else{
     check("public-whole-body:"+e.name,pub.includes("("+e.body+") := by\n  exact Iff.rfl"));
     check("public-original-binders:"+e.name,pub.includes("example "+e.binders+" :"));
   }
 }
 for(const e of input.imported){
   const owner=owners[e.owner.git_blob];
   check("imported-literal-owner-span:"+e.name,!!owner&&owner.body.slice(e.offset,e.offset+e.declaration.length)===e.declaration);
   check("imported-full-example:"+e.name,full.includes(e.body_check));
   check("imported-query:"+e.name,full.includes(e.audit_query));
   check("imported-balanced:"+e.name,checksFns.balanced(e.body_check));
   check("imported-argument-count:"+e.name,e.args.length===e.arity&&eq(checksFns.binderArgs(e.binders),e.args));
   if(e.kind==="theorem")check("imported-direct-all-args:"+e.name,e.body_check.endsWith("exact "+e.qualified+" "+e.args.join(" ")));
   else if(e.body!==null)check("imported-full-definition-body:"+e.name,e.body_check.includes("("+e.body+") := by"));
 }
 const queries=[...full.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 check("full53-queries",queries.length===53&&new Set(queries).size===53);
 check("full53-examples",(full.match(/^example\b/gm)||[]).length===53);
 check("public6-76",input.public.length===6&&input.public.reduce((n,e)=>n+e.arity,0)===76);
 check("imported47-189",input.imported.length===47&&input.imported.reduce((n,e)=>n+e.arity,0)===189);
 check("full53-265",input.public.length+input.imported.length===53&&[...input.public,...input.imported].reduce((n,e)=>n+e.arity,0)===265);
 check("full37-body-checks",[...input.public,...input.imported].filter(e=>e.kind!=="theorem").length===37);
 const parent=owners["16ffa2f61e42276f7f44478085a54ab835b7a19f"];
 const old=A.apiDecl(parent.body,"retain_same_actual_branch_history",parent.identity);
 const fresh=input.public.find(e=>e.name==="retain_same_ten_history");
 check("unchanged-original9-binders",old.binders===fresh.binders&&eq(old.args,fresh.args));
 const oldPred=A.apiDecl(parent.body,"ActualThirdBranchHistory",parent.identity);
 const newPred=input.public.find(e=>e.name==="ActualTenNextHistory");
 check("whole-parent-first",newPred.body.startsWith("ActualThirdBranchHistory t P d p g ∧\n  "));
 check("whole-old-existential-body-retained",newPred.body.includes(oldPred.body));
 const actual=input.versions.actual.body;
 check("one-parent-call",(actual.match(/have parent := retain_same_actual_branch_history/g)||[]).length===1);
 check("one-same-w-ancestry-call",(actual.match(/actual_12117_ancestry \(t - 5\) W w/g)||[]).length===1);
 check("guard-inside-selected-w",newPred.body.endsWith("(columnSum w W 3 = 10 → TenHistoryAt t W P w d p g)"));
 check("derived-width5",actual.includes("have hW : 5 ≤ W := by")&&actual.includes("have index : W - 1 - 0 = 3 := by omega"));
 check("derived-width6",actual.includes("have hW6 : 6 ≤ W := by")&&actual.includes("have index : W - 1 - 0 = 4 := by omega"));
 check("clock-v",actual.includes("have timeV : t - 5 - 1 = t - 6 := by omega"));
 check("clock-u",actual.includes("have timeU : t - 5 - 2 = t - 7 := by omega"));
 check("same-u-range-call",actual.includes("have ranges := same_ten_following_ranges U P")&&actual.includes("hd0 hd1 hd2 h3 h4 p4 following"));
 check("actual-audit-own-import",input.versions.actualAudit.body.startsWith("import P196.Direct196Nongrowth.TwoEntryActualTenNextHistory\n"));
 const raw=input.versions.raw.body;
 check("sole-raw-import",eq(raw.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineCore"]));
 check("exact-actual-imports",eq(actual.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenNextCore","import P196.Direct196Nongrowth.TwoEntryActualThirdBranchHistory"]));
 for(const key of ["raw","actual"])check("no-placeholder-or-new-axiom:"+key,!/^\s*(?:axiom|sorry|admit)\b/m.test(checksFns.scanLean(input.versions[key].body))&&!/\b(?:sorry|admit)\b/.test(checksFns.scanLean(input.versions[key].body)));
 for(const e of input.public.filter(e=>["retained_ng_maps_force_3097_tail","ten_at_retained_nine"].includes(e.name))){
  check("initial-raw-public-header:"+e.name,A.apiDecl(input.versions.initialRaw.body,e.name,input.versions.initialRaw.identity).header===e.header);
 }
 const donor=owners[input.donor.identity.git_blob];
 for(const h of input.donor.helpers){
  const name=h.name||h[0];const d=decl(donor.body,name),r=decl(raw,name);
  const trim=x=>x?.split("\n\n/--")[0].trim();
  check("literal-private-donor:"+name,trim(d)===trim(r));
 }
 for(const d of input.inverse.deltas){
  const old=Object.values(input.versions).find(v=>v.identity.git_blob===d.old.git_blob);
  const ne=Object.values(input.versions).find(v=>v.identity.git_blob===d.selected.git_blob);
  check("delta-versions-present:"+d.label,!!old&&!!ne);
  if(old&&ne){const s=d.span;
   check("delta-forward:"+d.label,old.body.slice(0,s.offset)+s.after+old.body.slice(s.offset+s.before.length)===ne.body);
   check("delta-reverse:"+d.label,ne.body.slice(0,s.offset)+s.before+ne.body.slice(s.offset+s.after.length)===old.body);
  }
 }
 return {status:checks.every(c=>c.pass)?"PASS_DATA_API_ONLY_UNCOMPILED":"DATA_CHECK_FAILURE",checks,total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),native_runs:0,finite_case_enumerations:0};
}

