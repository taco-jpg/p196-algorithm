"use strict";
function auditTerminalLateSources(g,levels,pin) {
 const declarations=[],printRows=[];
 let checks=0;
 function ck(v,m){checks++;if(!v)throw Error("AUTHOR_SOURCE_CHECK: "+m);}
 const mods=new Set(g.files.map(f=>f.module)),built=new Set();
 for(const f of g.files){
  ck(f.pin.git_blob===pin(f.text).git_blob,"source identity");
  ck(!/\bsorry\b|\baxiom\b(?!s)|native_decide/.test(f.text),"no admitted source");
  ck(f.path.endsWith(".lean.txt"),"pending extension");
  ck(f.imports.every(m=>!mods.has(m)||built.has(m)),"topological order");
  ck(f.text.includes("namespace "+g.namespace+"\n")&&f.text.endsWith("end "+g.namespace+"\n"),"namespace");
  const positions=[...f.text.matchAll(/^(?:def|theorem) ([A-Za-z][A-Za-z0-9_]*)\b/gm)].map(m=>({index:m.index,name:m[1]}));
  for(let i=0;i<positions.length;i++){
   const x=positions[i],end=positions[i+1]?.index??f.text.indexOf("\nend "+g.namespace,x.index);
   let full=f.text.slice(x.index,end);const pi=full.indexOf("\n#print axioms ");if(pi>=0)full=full.slice(0,pi);
   full=full.trimEnd();const sep=full.indexOf(":=");ck(sep>0,"definition separator");
   const type=full.slice(0,sep).trimEnd(),body=full.slice(sep+2).trim();
   declarations.push({module:f.module,name:x.name,qualified_name:g.namespace+"."+x.name,type,body,full,full_pin:pin(full),type_pin:pin(type),body_pin:pin(body)});
  }
  const prints=[...f.text.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
  ck(prints.every(n=>positions.some(d=>d.name===n)),"all prints own declarations");
  printRows.push({module:f.module,commands:prints.map(n=>g.namespace+"."+n),print_count:prints.length});
  built.add(f.module);
 }
 for(const p of g.phases){
  ck(JSON.stringify(p.rows)===JSON.stringify(levels[p.phase-53].rows),"exact retained physical rows");
  ck(p.count===p.rows.length,"row count");if(p.phase===65){ck(p.count===0,"terminal empty");continue;}
  const parts=g.parts.filter(x=>x.phase===p.phase),groups=g.groups.filter(x=>x.phase===p.phase);
  ck(JSON.stringify(parts.flatMap(x=>x.rows))===JSON.stringify(p.rows),"complete32 partitions");
  ck(JSON.stringify(groups.flatMap(x=>x.rows))===JSON.stringify(p.rows),"complete8 groups");
  for(const q of parts){
   ck(q.rows.length>0&&q.rows.length<=32,"part bound");
   const d=declarations.find(x=>x.name===q.theorem);
   ck(d.type==="theorem "+q.theorem+" :\n    treeStepClaim "+p.phase+" "+q.source+" tree"+(p.phase+1)+" (headGuard "+(p.phase+1)+")","full part statement");
   ck(d.body==="by\n  unfold treeStepClaim\n  decide +kernel","full part proof");
  }
  for(const q of groups)ck(q.parts.length>0&&q.parts.length<=8,"group bound");
  const d=declarations.find(x=>x.name==="step"+p.phase);
  ck(d.type==="theorem step"+p.phase+" :\n    treeStepClaim "+p.phase+" at"+p.phase+" tree"+(p.phase+1)+" (headGuard "+(p.phase+1)+")","public step exact");
  ck(d.body.includes("rewrite [partition"+p.phase+"]"),"nonclosing rewrite");
 }
 ck(g.phases[0].rows.length===218&&g.phases.at(-1).rows.length===0,"endpoints");
 ck(!g.phases[0].rows.some(q=>JSON.stringify(q)==="[12,10,7,8,11,16,8]"),"positive source excluded");
 const publicNames=new Set(["headGuard","empty65",...Array.from({length:13},(_,i)=>"tree"+(53+i)),...Array.from({length:13},(_,i)=>"at"+(53+i)),...Array.from({length:12},(_,i)=>"step"+(53+i))]);
 const api=declarations.filter(x=>publicNames.has(x.name));
 ck(api.length===40,"complete public API");
 return{checks,declarations,public_api:api,print_rows:printRows};
}
