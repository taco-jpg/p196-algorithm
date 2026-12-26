function declarations(src){
 const marks=[...src.matchAll(/^(?:(private)\s+)?(theorem|def|lemma|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 return marks.map((m,i)=>{const end=i+1<marks.length?marks[i+1].index:src.search(/^#print /m);let text=src.slice(m.index,end<0?src.length:end).trimEnd();text=text.replace(/\n\s*\/--[\s\S]*$/,"").trimEnd();const at=text.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],raw_type:text.slice(m[0].length,at),text};});
}

function binderNames(type){
 let depth=0,start=-1,names=[];
 for(let i=0;i<type.length;i++){
  const c=type[i];
  if(depth===0&&c===":")break;
  if(c==="("||c==="{"||c==="["){if(depth===0)start=i;depth++;}
  else if(c===")"||c==="}"||c==="]"){depth--;if(depth===0&&start>=0){const body=type.slice(start+1,i);const colon=body.indexOf(":");if(colon>=0)names.push(...body.slice(0,colon).trim().split(/\s+/).filter(Boolean));start=-1;}}
 }
 return names;
}

function verifySource35LocationRepair(I,U,G,declarations,binderNames){
  const checks=[]; function check(name,pass,detail){checks.push({name,pass:!!pass,detail});}
  function pin(t){const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};}
  const old=I.before_source,cur=I.after_source,d=I.delta;
  const a=declarations(old),b=declarations(cur),publics=b.filter(x=>!x.private);
  check("old source is the measured failed source",pin(old).git_blob===I.original_target.source_git_blob);
  check("old imported audit is the original paired audit",pin(I.before_audit).git_blob===I.original_target.audit_git_blob);
  check("one exact old location span",old.split(d.before).length===2);
  check("one exact new location span",cur.split(d.after).length===2);
  check("complete forward substitution",old.replace(d.before,d.after)===cur);
  check("complete inverse substitution",cur.replace(d.after,d.before)===old);
  check("only whitespace changed",old.replace(/\s+/g,"")===cur.replace(/\s+/g,""));
  check("four whitespace bytes removed",pin(old).bytes-pin(cur).bytes===4);
  check("tactic and all fifteen locations share one line",d.after.indexOf("\n")===-1&&d.after.split(" at ")[1].trim().split(/\s+/).length===15);
  check("paired audit unchanged byte for byte",I.before_audit===I.after_audit);
  check("five declarations retained",a.length===5&&b.length===5);
  check("two public declarations retained",publics.length===2);
  for(let j=0;j<a.length;j++){
    check("declaration name retained: "+a[j].name,a[j].name===b[j].name);
    check("complete signature retained: "+a[j].name,a[j].raw_type===b[j].raw_type);
    check("proof token stream retained: "+a[j].name,a[j].text.replace(/\s+/g,"")===b[j].text.replace(/\s+/g,""));
  }
  const ex=[...I.after_audit.matchAll(/^example([\s\S]*?)\s*:=/gm)].map(m=>m[1].trim());
  const types={},raw_types={},counts={};
  for(let j=0;j<publics.length;j++){
    const p=publics[j],fqn=I.module+"."+p.name;
    types[fqn]=p.raw_type.trim();raw_types[fqn]=p.raw_type;counts[fqn]=binderNames(p.raw_type).length;
    check("complete audit type agrees: "+p.name,p.raw_type.trim()===ex[j]);
    check("expected public caller count: "+p.name,counts[fqn]===[22,16][j]);
    check("source FQN print retained: "+p.name,cur.includes("#print axioms "+fqn));
    check("audit FQN print retained: "+p.name,I.after_audit.includes("#print axioms "+fqn));
  }
  check("only Foundation is directly imported",JSON.stringify([...cur.matchAll(/^import (\S+)/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
  check("autoImplicit safeguard retained",cur.includes("set_option autoImplicit false"));
  check("async setting retained",cur.includes("set_option Elab.async false"));
  check("no placeholder proof or custom axiom command",!/(^|\s)(sorry|admit)(\s|$)|^\s*axiom\s/m.test(cur));
  check("saved diagnostic identifies exact line94 parser failure",I.diagnostic.includes("Source35FifthColumnConstraint.lean:94:4: error: expected '*' or checkColGt"));
  check("saved diagnostic is the preserved643-byte Git object",pin(I.diagnostic).bytes===643&&pin(I.diagnostic).git_blob==="3008433c23e5c8a5edb1bd9e4ae3337845b83be5");
  return {schema:"p196-source35-location-repair-author-checks-v1",status:checks.every(x=>x.pass)?"AUTHOR_STATIC_PASS_NATIVE_PENDING":"AUTHOR_STATIC_FAILURE",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source:pin(cur),audit:pin(I.after_audit),public_types:types,raw_public_types:raw_types,argument_counts:counts,native_execution:false,mathematical_replay:false};
}
