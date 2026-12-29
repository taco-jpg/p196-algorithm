function inspectG9(input,hash) {
  const checks=[];
  const add=(name,pass,detail)=>checks.push({name,pass,detail});
  const ws=s=>s.replace(/\s+/g," ").trim();
  function topColon(s){let p=0,b=0,c=0;for(let j=0;j<s.length;j++){const x=s[j];if(x==="(")p++;else if(x===")")p--;else if(x==="[")b++;else if(x==="]")b--;else if(x==="{")c++;else if(x==="}")c--;else if(x===":"&&p===0&&b===0&&c===0)return j;}throw Error("no top colon");}
  function statement(s,kind){const re=kind==="theorem"?/^theorem ([^\s]+)/gm:/^example\b/gm;const matches=[...s.matchAll(re)];return matches.map(m=>{const st=m.index+m[0].length,e=s.indexOf(":= by",st);if(e<0)throw Error("missing proof delimiter");const t=s.slice(st,e).trim(),c=topColon(t);return {name:kind==="theorem"?m[1]:"example",header:t.slice(0,c).trim(),result:t.slice(c+1).trim(),at:m.index};});}
  function strip(s){s=s.trim();for(;;){if(s[0]!=="(")return s;let d=0,end=-1;for(let j=0;j<s.length;j++){if(s[j]==="(")d++;if(s[j]===")")d--;if(d===0){end=j;break;}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}}
  function andSplit(s){s=strip(s);let d=0;for(let j=0;j<s.length;j++){if(s[j]==="(")d++;else if(s[j]===")")d--;else if(s[j]==="∧"&&d===0)return [s.slice(0,j).trim(),s.slice(j+1).trim()];}throw Error("no root conjunction");}
  function existsBody(s){s=strip(s);if(!s.startsWith("∃ "))throw Error("missing root existential");const j=s.indexOf(",");return {binder:s.slice(0,j),body:s.slice(j+1).trim()};}
  function project(s,path){for(const a of path){const v=andSplit(s);s=v[a-1];}return strip(s);}
  function count(header){let n=0,d=0,st=-1;for(let j=0;j<header.length;j++){const ch=header[j];if(ch==="("){if(d===0)st=j+1;d++;}else if(ch===")"){d--;if(d===0){const inner=header.slice(st,j);const colon=topColon(inner);n+=inner.slice(0,colon).trim().split(/\s+/).length;}}}return n;}
  const selection=input.selection,src=input.sources,sup=input.suppliers;
  for(const [k,expected] of Object.entries(selection)){const got=hash(src[k]);add("identity."+k,got.git_blob===expected.git_blob&&got.sha256===expected.sha256&&got.bytes===expected.bytes,got);}
  const sc=statement(src.Scalar,"theorem"),ph=statement(src.Physical,"theorem"),ac=statement(src.Actual,"theorem");
  const sa=statement(src.ScalarAudit,"example"),pa=statement(src.PhysicalAudit,"example"),aa=statement(src.ActualAudit,"example");
  const old=statement(sup.parent_source,"theorem"),oldA=statement(sup.parent_audit,"example");
  add("roster.public",JSON.stringify([sc.length,ph.length,ac.length])===JSON.stringify([2,1,1]),[...sc,...ph,...ac].map(x=>x.name));
  add("roster.audit",JSON.stringify([sa.length,pa.length,aa.length])===JSON.stringify([3,2,2]),{scalar:sa.length,physical:pa.length,actual:aa.length});
  add("binder.counts",JSON.stringify([...sc,...ph,...ac].map(x=>count(x.header)))===JSON.stringify([16,10,17,21]),[...sc,...ph,...ac].map(x=>count(x.header)));
  add("scalar.named.full16",ws(sc[0].header)===ws(sa[0].header)&&ws(sc[0].result)===ws(sa[0].result),null);
  add("scalar.named.full10",ws(sc[1].header)===ws(sa[2].header)&&ws(sc[1].result)===ws(sa[2].result),null);
  add("scalar.expanded.full16header",ws(sc[0].header)===ws(sa[1].header),null);
  add("physical.named.full17",ws(ph[0].header)===ws(pa[0].header)&&ws(ph[0].result)===ws(pa[0].result),null);
  add("actual.named.full21",ws(ac[0].header)===ws(aa[0].header)&&ws(ac[0].result)===ws(aa[0].result),null);
  add("actual.full21_original_header",ac[0].header===old[0].header&&aa[1].header===oldA[1].header,{actual:count(ac[0].header),parent:count(old[0].header)});
  const root=andSplit(ac[0].result),rootE=andSplit(aa[1].result);
  add("actual.entire_parent_literal",strip(root[0])===strip(old[0].result),{parent_chars:strip(old[0].result).length});
  add("actual.entire_expanded_parent_literal",strip(rootE[0])===strip(oldA[1].result),{parent_chars:strip(oldA[1].result).length});
  const oldW=existsBody(andSplit(old[0].result)[1]),newW=existsBody(root[1]),oldWE=existsBody(andSplit(oldA[1].result)[1]),newWE=existsBody(rootE[1]);
  add("actual.same_six_binders",newW.binder===oldW.binder&&newWE.binder===oldWE.binder,{named:newW.binder,expanded:newWE.binder});
  add("actual.entire_same_witness_literal",strip(andSplit(newW.body)[0])===strip(oldW.body),{chars:strip(oldW.body).length});
  add("actual.entire_expanded_same_witness_literal",strip(andSplit(newWE.body)[0])===strip(oldWE.body),{chars:strip(oldWE.body).length});
  const base=project(oldW.body,Array(10).fill(1));
  add("actual.ten_left_projection",base.startsWith("Canonical (orbit 196 (T - 7)) a K ∧")&&base.includes("AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L")&&!base.includes("NineSevenTwelveSuccessorPorts"),base);
  const previous=project(oldW.body,[2]);
  add("actual.previous_guard_and_ports",previous.includes("columnSum p L 6 = 7 →")&&previous.includes("columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧")&&previous.includes("NineSevenTwelveSuccessorPorts"),previous);
  add("physical.whole_prior_first",andSplit(ph[0].result)[0]==="NineSevenTwelveSuccessorPorts b s q u H J K L",null);
  const opens=s=>[...s.matchAll(/^open ([^\n]+)$/gm)].flatMap(m=>m[1].split(/\s+/));
  add("actual.audit_old_namespaces_preserved",opens(sup.parent_audit).every(x=>opens(src.ActualAudit).includes(x)),{old:opens(sup.parent_audit).length,current:opens(src.ActualAudit).length});
  for(const k of ["Scalar","Physical","Actual"])add("safety."+k,!/\b(sorry|admit|axiom)\b/.test(src[k].replace(/^#print axioms[^\n]*$/gm,""))&&!/set_option (?:kernel\.|debug\.skipKernelTC|debug\.skipCheck)/.test(src[k]),null);
  return {checks,contracts:{scalar:sc,physical:ph,actual:ac,scalarAudit:sa,physicalAudit:pa,actualAudit:aa,parent:old,parentAudit:oldA},newClause:andSplit(newW.body)[1],newExpandedClause:andSplit(newWE.body)[1],baseProjection:base};
}
