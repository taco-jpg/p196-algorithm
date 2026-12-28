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
 const checks=[];const check=(name,ok)=>checks.push({name,pass:!!ok});
 const {source,audit,api}=input,x=extract(source,audit,api.module);
 check("source pin",pinEq(H(source),api.source));check("audit pin",pinEq(H(audit),api.audit));
 for(const key of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"])check("complete "+key,same(x[key],api[key]));
 check("full source and imported types",same(x.full_public_types,x.full_expanded_types));check("raw source and imported types",same(x.raw_public_types,x.raw_expanded_types));
 check("one public endpoint",x.endpoints.length===1&&api.explicit_imported_types===1);
 const name=x.endpoints[0];check("nine complete callers",x.calls[name].name===name&&same(x.calls[name].args,x.argument_order[name])&&x.explicit_argument_counts[name]===9);
 for(const r of input.ordinary_references)check("whole ordinary pin "+r.path,pinEq(H(r.content),r.hash)&&r.complete===true);
 const donor=declarations(input.ordinary_references[3].content);
 for(const n of input.literal_helpers)check("literal accepted helper "+n,x.declarations.find(d=>d.name===n)?.text===donor.find(d=>d.name===n)?.text);
 check("thirteen helper names",input.literal_helpers.length===13);
 const accepted=JSON.parse(input.ordinary_references[2].content);
 check("accepted cover source",accepted.status==="passed"&&accepted.source_commit===input.ordinary_references[0].ref&&accepted.source.blob===H(input.ordinary_references[0].content).git_blob);
 check("accepted generic cover used",source.includes("two_ten_twelve_incoming_cover p L ha (by omega) h0 (Or.inl h1)"));
 check("late clock theorem unused",!source.includes("late_two_ten_twelve_incoming"));
 check("both growing arms retained",source.includes("⟨hp1,hl2,hh1,_h10⟩ | ⟨hp1,hl2,hh1,_h10⟩"));
 check("reflected fourth obstruction",source.includes("have hreflect : 6 ≤ (7+9*b+c)%10"));
 check("same predecessor and full join",x.full_public_types[name].includes("Canonical (orbit 196 (k-1)) p W")&&x.full_public_types[name].includes("∀ i : Nat, i < W →"));
 check("full carry ports",x.full_public_types[name].includes("carry (columnSum p W) 4 = 1")&&x.full_public_types[name].includes("carry (columnSum p W) (W-4) = 0"));
 check("next wrap retained",source.includes("x = 9+9*c ∧ b ≤ c ∧ t ≤ c"));
 check("no placeholder",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s/m.test(source));
 check("source only",api.status==="SOURCE_ONLY_UNCOMPILED_PARTIAL_FRONTIER"&&api.native_acceptance===false);
 return {schema:"p196-two-ten-fifteen-four-source-checks-v1",status:checks.every(c=>c.pass)?"SOURCE_CHECKS_PASS_NATIVE_PENDING":"FAIL",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,native_execution:false,independent_review:false};
}
module.exports={run};
