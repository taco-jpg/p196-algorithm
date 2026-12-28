"use strict";
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function pinEq(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
function declarations(s){
 const d=[...s.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 return d.map((m,i)=>{let text=s.slice(m.index,i+1<d.length?d[i+1].index:s.length);
  text=text.split(/^#print axioms/m)[0].split(/^end /m)[0].replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();
  return {name:m[3],private:!!m[1],kind:m[2],text,index:m.index,line:s.slice(0,m.index).split("\n").length};});
}
function extract(source,audit,module){
 const ds=declarations(source),ps=ds.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)];
 const r={endpoints:ps.map(d=>module+"."+d.name),full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{},declarations:ds};
 function args(t){let i=0,ns=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;let st=++i,dep=1,col=-1;
   for(;i<t.length&&dep;i++){if(t[i]==="(")dep++;if(t[i]===")")dep--;if(t[i]===":"&&dep===1&&col<0)col=i;}
   if(dep||col<0)throw Error("Malformed binder");ns.push(...t.slice(st,col).trim().split(/\s+/));}
  if(t[i]!==":")throw Error("Missing result colon");return ns;}
 if(ex.length!==ps.length)throw Error("Imported example count");
 for(let i=0;i<ps.length;i++){const d=ps[i],name=r.endpoints[i],at=d.text.indexOf(d.name)+d.name.length,end=d.text.indexOf(":=",at);
  const es=ex[i].index+ex[i][0].length,ee=audit.indexOf(":=",es),next=i+1<ex.length?ex[i+1].index:audit.length;
  r.raw_public_types[name]=d.text.slice(at,end);r.raw_expanded_types[name]=audit.slice(es,ee);
  r.full_public_types[name]=r.raw_public_types[name].trim();r.full_expanded_types[name]=r.raw_expanded_types[name].trim();
  r.argument_order[name]=args(r.raw_public_types[name]);r.explicit_argument_counts[name]=r.argument_order[name].length;
  const body=audit.slice(ee,next).split(/^#print axioms/m)[0].trim();
  const c=/^:=\s*by\s+exact\s+([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
  if(!c)throw Error("Missing exact full imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }
 return r;
}


function run(input,H){
 const checks=[];const ck=(name,ok)=>checks.push({name,pass:!!ok});
 const {source,audit,api,extension,parent,obstruction}=input;
 const x=extract(source,audit,api.module),p=extract(parent.source.content,parent.audit.content,parent.api.module),o=extract(obstruction.source.content,obstruction.audit.content,obstruction.api.module);
 ck("exact current source pin",pinEq(H(source),api.source));
 ck("exact current audit pin",pinEq(H(audit),api.audit));
 ck("current actual source origin",api.source_origin===input.current_core);
 ck("current actual audit origin",api.audit_origin===input.current_core);
 for(const k of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"])ck("complete selection "+k,same(x[k],api[k]));
 ck("one complete public imported endpoint",x.endpoints.length===1&&api.explicit_imported_types===1);
 ck("all four type maps agree",same(x.raw_public_types,x.raw_expanded_types)&&same(x.full_public_types,x.full_expanded_types));
 const name=x.endpoints[0],raw=x.raw_public_types[name],pn=extension.parent_theorem,op=obstruction.api.module+".actual196_ten_four_three_nine_impossible";
 ck("full raw type1924",H(raw).bytes===1924);
 ck("all nine exact callers",x.explicit_argument_counts[name]===9&&x.calls[name].name===name&&same(x.calls[name].args,x.argument_order[name]));
 ck("parent current source authority",parent.source.ref===parent.api.source_origin&&pinEq(parent.source.hash,parent.api.source));
 ck("parent original audit authority",parent.audit.ref===parent.api.audit_origin&&pinEq(parent.audit.hash,parent.api.audit));
 ck("parent complete source/audit type",p.raw_public_types[pn]===p.raw_expanded_types[pn]&&p.raw_public_types[pn]===extension.parent_raw);
 ck("literal whole parent1902",H(extension.parent_raw).bytes===1902&&p.raw_public_types[pn]===parent.api.raw_public_types[pn]);
 ck("exact new type",raw===extension.new_raw&&name===extension.new_theorem);
 ck("only22 UTF8 bytes added",H(raw).bytes-H(extension.parent_raw).bytes===22&&extension.raw_added_bytes===22);
 ck("exact forward type extension",extension.parent_raw.slice(0,-1)+extension.guard+" "===raw);
 ck("whole inverse with separator retained",raw.slice(0,-(extension.guard+" ").length)+" "===extension.parent_raw);
 ck("guard is only a0 implies c1",extension.guard===" ∧ (a = 0 → c = 1)");
 const gr=JSON.parse(parent.genuine.content);
 ck("whole current parent genuine schema/status",gr.schema==="p196-independent-source-api-review-v1"&&gr.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("parent genuine exact origins",gr.source_origin===parent.source.ref&&gr.audit_origin===parent.audit.ref);
 ck("parent genuine complete full/raw interface",gr.full_public_types[pn]===p.full_public_types[pn]&&gr.raw_public_types[pn]===p.raw_public_types[pn]);
 ck("obstruction actual source exact",obstruction.source.ref===obstruction.api.source_origin&&pinEq(obstruction.source.hash,obstruction.api.source));
 ck("obstruction complete source/audit exact",o.raw_public_types[op]===o.raw_expanded_types[op]&&o.raw_public_types[op]===obstruction.api.raw_public_types[op]);
 ck("obstruction nine full callers",o.explicit_argument_counts[op]===9&&same(o.calls[op].args,o.argument_order[op]));
 ck("only two research imports",same([...source.matchAll(/^import (\S+)/gm)].map(m=>m[1]),[parent.api.module,obstruction.api.module]));
 ck("two declarations only",x.declarations.length===2&&x.declarations[0].private&&x.declarations[0].name==="low_second_guard");
 const d=x.declarations[1].text;
 const obt=/obtain ⟨([\s\S]*?)⟩ :=/.exec(d)[1].replace(/\s+/g,"").split(",");
 const ret=/  exact ⟨([\s\S]*?)⟩\s*$/.exec(d)[1].replace(/\s+/g,"").split(",");
 ck("every parent witness returned in same order",same(obt,ret.slice(0,-1))&&ret.at(-1)==="hselect");
 ck("same two canonical history witnesses",obt.includes("hcanP")&&obt.includes("hcanQ")&&d.includes("((k-1)-1) L q hcanQ"));
 ck("both map joins retained",obt.includes("hjoinP")&&obt.includes("hjoinQ")&&raw.includes("nextColumns (columnSum p W) W i = columnSum d W i")&&raw.includes("nextColumns (columnSum q L) L i = columnSum p W i"));
 ck("both low/reflected histories retained",["hlowP","hhighP","hlowQ","hhighQ"].every(n=>obt.includes(n)));
 ck("boundary7and8 retained",obt.includes("h7")&&obt.includes("h8")&&raw.includes("(L = 7 → c = 1 ∧ t = b)")&&raw.includes("(L = 8 → c = t)"));
 ck("existing correlated bits retained",["hab","hbb","hcb","htb","hbc","htc"].every(n=>obt.includes(n)));
 ck("cut uses same actual q exterior",d.includes("have hq := hpreQ")&&d.includes("simp only [ha0,hb0,hc0,Nat.mul_zero,Nat.add_zero,List.cons.injEq,and_true] at hq"));
 ck("width premise is explicit5to7toL",d.includes("(Nat.le_trans (by decide : 5 ≤ 7) hL7)"));
 ck("full actual cut callers",d.includes("((k-1)-1) L q hcanQ")&&d.includes("hq.1 hq.2.1 hq.2.2.1 hq.2.2.2"));
 ck("guard uses retained b<=c",d.includes("have hselect := low_second_guard a b c hcb hbc hcut"));
 ck("no reconstructed predecessors",!/\b(actual_predecessor|canonical_exists)\b/.test(source));
 ck("no broad arithmetic after full parent destructuring",!/\bomega\b/.test(d));
 const pr=t=>[...t.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
 ck("source and audit axiom prints",same(pr(source),x.endpoints)&&same(pr(audit),x.endpoints));
 ck("no proof placeholders or unavailable tactics",!/\b(sorry|admit|native_decide|by_contra|norm_num)\b|^\s*axiom\s/m.test(source));
 ck("new source and both suppliers remain native pending",api.native_acceptance===false&&parent.api.native_acceptance===false&&obstruction.api.native_acceptance===false&&input.lean_invocations===0);
 for(const r of input.ordinary_references)ck("complete current ordinary reference "+r.ref+":"+r.path,r.complete&&pinEq(H(r.content),r.hash));
 return {schema:"p196-author-source-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,new_lean_executions:0,prior_math_suite_replays:0};
}
module.exports={run,extract,declarations};
