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
 const C=[];const check=(name,ok)=>C.push({name,pass:!!ok});
 const R=Object.fromEntries(input.records.map(r=>[r.id,r]));
 for(const r of input.records)check("complete ordinary reference "+r.id,r.complete===true&&pinEq(H(r.content),r.hash));
 const source=R.source.content,old=R.baseline.content,audit=R.audit.content,oa=R.originalAudit.content,prior=JSON.parse(R.priorReview.content),binding=JSON.parse(R.bindingRecord.content),frames=JSON.parse(R["REPAIR_FRAMES.json"].content).frames;
 const module=prior.module,x=extract(source,audit,module),oldx=extract(old,oa,module);
 check("current source actual binding",binding.source_core===input.source_core&&pinEq(H(source),binding.source));
 check("current literal audit copy",audit===oa&&pinEq(H(audit),binding.audit));
 check("prior independent source authority",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.source.commit===R.baseline.ref&&pinEq(H(old),prior.source));
 check("prior original audit authority",prior.audit.commit===R.originalAudit.ref&&prior.audit.path===R.originalAudit.path&&pinEq(H(oa),prior.audit));
 check("six frames",frames.length===6);
 let forward=old;
 for(const f of frames){check("unique forward "+f.label,forward.split(f.before).length===2);forward=forward.replace(f.before,f.after);}
 check("whole forward exact",forward===source);
 let inverse=source;
 for(const f of [...frames].reverse()){check("unique inverse "+f.label,inverse.split(f.after).length===2);inverse=inverse.replace(f.after,f.before);}
 check("whole inverse exact",inverse===old);
 check("exact537-byte extension",H(source).bytes-H(old).bytes===537);
 check("imports namespace options header literal",source.slice(0,source.indexOf("private def NgCell"))===old.slice(0,old.indexOf("private def NgCell")));
 check("only accepted Foundation import",same([...source.matchAll(/^import (\S+)/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 const D=declarations(source),O=declarations(old),byName=Object.fromEntries(D.map(d=>[d.name,d]));
 check("41 current declarations",D.length===41&&D.filter(d=>d.private).length===39);
 check("37 prior private declarations",O.filter(d=>d.private).length===37);
 for(const d of O){
   check("literal header "+d.name,d.text.slice(0,d.text.indexOf(":="))===byName[d.name].text.slice(0,byName[d.name].text.indexOf(":=")));
   if(d.private||d.name.endsWith("_width_lower"))check("literal whole declaration "+d.name,d.text===byName[d.name].text);
 }
 check("only two new helpers",same(D.filter(d=>!O.some(q=>q.name===d.name)).map(d=>d.name),["frontier_clock_rewrites","frontier_clock_bounds"]));
 check("Nat-only rewrites",byName.frontier_clock_rewrites.text==="private theorem frontier_clock_rewrites (k : Nat) :\n    (k-1)-1 = k-2 ∧ (k-2)-1 = k-3 := by\n  omega");
 check("Nat-only strict bounds",byName.frontier_clock_bounds.text==="private theorem frontier_clock_bounds (k : Nat) (hk : 0 < k-2) :\n    3 ≤ k ∧ (k-2) < (k-1) ∧ (k-3) < (k-2) := by\n  omega");
 for(const key of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){
   check("baseline complete "+key,same(x[key],oldx[key]));
   check("prior genuine complete "+key,same(x[key],prior[key]));
 }
 check("current raw source/audit equality",same(x.raw_public_types,x.raw_expanded_types));
 check("raw UTF8 lengths3921/226",same(x.endpoints.map(n=>H(x.raw_public_types[n]).bytes),[3921,226]));
 check("trimmed UTF8 lengths3915/220",same(x.endpoints.map(n=>H(x.full_public_types[n]).bytes),[3915,220]));
 for(const n of x.endpoints)check("complete caller "+n,x.calls[n].name===n&&same(x.calls[n].args,x.argument_order[n])&&x.explicit_argument_counts[n]===9);
 const prints=t=>[...t.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
 check("current source axiom commands",same(prints(source),x.endpoints));check("current audit axiom commands",same(prints(audit),x.endpoints));
 const frontierText=byName.actual196_nine_fourteen_ten_twelve_return_frontier.text;const proof=frontierText.slice(frontierText.indexOf(":= by")+5);
 check("first canonical clock projection",proof.includes("have hclock2 : (k-1)-1 = k-2 := (frontier_clock_rewrites k).1\n    rw [hclock2] at hcanQ"));
 check("second canonical clock projection",proof.includes("have hclock3 : (k-2)-1 = k-3 := (frontier_clock_rewrites k).2\n    rw [hclock3] at hcanR"));
 check("same actual positive nested clock",proof.includes("⟨hkQ,_hstrictQ,r,M,hcanR,haR,hMR,hnextR,hjoinR,hR⟩")&&proof.includes("have hclocks := frontier_clock_bounds k hkQ"));
 check("nongrowing width transitivity",proof.includes("hMW ▸ (Nat.le_trans (by decide : 8 ≤ 9) hM9)"));
 check("nested growing width addition",proof.includes("have hb : 8 ≤ M+1 := Nat.add_le_add_right hM7 1\n        exact hplus ▸ hb"));
 check("outer growing width addition",proof.includes("have hb : 8 ≤ L+1 := Nat.add_le_add_right hL7 1\n      exact hplus ▸ hb"));
 check("three explicit clock conclusions",proof.includes("hclocks.1,hclocks.2.1,hclocks.2.2"));
 check("whole original nested payload returned",proof.includes("hcanR,haR,hMR,hnextR,hjoinR,hR⟩"));
 check("whole original growing payload returned",proof.includes("hnextP,hjoinP,Or.inr hgCase⟩"));
 check("no frontier broad omega remains",!proof.includes("omega"));
 check("no new placeholder or unsupported tactic",!/\b(sorry|admit|native_decide|by_contra|norm_num)\b|^\s*axiom\s/m.test(source));
 for(const [role,pathKey]of[["source","source_path"],["audit","audit_path"]]){
  const p=input.actual_metadata[pathKey],r=role==="source"?R.source:R.originalAudit;
  check("actual "+role+" Git leaf",p.leaf.type==="blob"&&p.leaf.sha===r.hash.git_blob&&p.leaf.size===r.hash.bytes&&p.commit.sha===r.ref);
 }
 check("current author parent",input.actual_metadata.author_final_commit.sha===input.author_final);
 check("no original native or replay operations",Object.values(input.operations).every(n=>n===0));
 return {schema:"p196-clock-repair-independent-source-checks-v1",status:C.every(c=>c.pass)?"SOURCE_API_PASS_NATIVE_PENDING":"FAIL",passed:C.filter(c=>c.pass).length,failed:C.filter(c=>!c.pass).length,checks:C,native_acceptance:false};
}
module.exports={run,extract};
