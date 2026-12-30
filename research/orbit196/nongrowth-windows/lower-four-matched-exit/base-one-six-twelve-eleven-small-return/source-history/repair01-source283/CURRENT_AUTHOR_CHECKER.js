function check283repair(H,R,old,cur,audit,log,delta){
 const checks=[];const add=(name,pass,details)=>{checks.push({name,pass:!!pass,details});if(!pass)throw Error(name);};
 const pin=s=>H.fingerprint(s);
 add("exact original source",pin(old).git_blob_sha1==="40d1bd9a60095a80d285b8d60a0fee10201926d8");
 add("exact current source",pin(cur).git_blob_sha1===delta.current.git_blob_sha1);
 add("unchanged full audit",pin(audit).git_blob_sha1==="33af0fb6d21b163ac1539f1669a9799bd7388b37");
 add("whole actual raw log",pin(log).bytes===7009&&pin(log).git_blob_sha1==="4a05fa0e3c69a84885d582b8a44c611206f0e35f");
 let f=old;for(const g of delta.groups){add("unique forward "+g.name,f.split(g.old).length===2);f=f.replace(g.old,g.new);}add("whole forward",f===cur);
 let r=cur;for(const g of [...delta.groups].reverse()){add("unique inverse "+g.name,r.split(g.new).length===2);r=r.replace(g.new,g.old);}add("whole inverse",r===old);
 const split=s=>{const ms=[...s.matchAll(/^(?:private )?(?:theorem|def)\s+([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>({name:m[1],raw:s.slice(m.index,ms[i+1]?.index??s.indexOf("\n#check",m.index)),start:m.index}));};
 const od=split(old),nd=split(cur),name="same_selected_six_twelve_eleven_small_return";
 add("all declarations retained",JSON.stringify(od.map(d=>d.name))===JSON.stringify(nd.map(d=>d.name)));
 add("all other declarations exact",od.filter(d=>d.name!==name).every(d=>nd.find(n=>n.name===d.name).raw===d.raw),{count:od.length-1});
 const op=R.declaration(old,name),np=R.declaration(cur,name);
 add("whole public header and result exact",op.header===np.header&&op.result===np.result);
 add("all22 callers exact",op.groups.length===22&&JSON.stringify(op.groups)===JSON.stringify(np.groups));
 add("imports options namespace exact",old.slice(0,od[0].start)===cur.slice(0,nd[0].start));
 const q=s=>s.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
 add("source two queries exact",q(cur).length===2&&JSON.stringify(q(old))===JSON.stringify(q(cur)));
 add("audit two queries exact-body retained",q(audit).length===2);
 const lets="let T := nextColumns U L\nlet R := nextColumns T L\nlet n := (((((finish+1)+1)+1)+1)+1)\nlet j := n+1\nlet k := j+1\nlet l := k+1\nlet m := l+1\n";
 const aliases=[];for(const g of delta.groups){
  if(!g.new.startsWith(g.old))throw Error("not insertion");
  for(const line of g.new.slice(g.old.length).trim().split("\n")){
   const m=line.trim().match(/^change (.+) at (\w+)$/);if(!m)throw Error("not typed change");
   const index=g.name==="same_k_frame"?"k":g.name==="same_m_rejected_nine_frame"?"m":"l";
   const beforeIndex={k:"(j+1)",l:"(k+1)",m:"(l+1)"}[index];
   const before=m[1].replace(new RegExp("\\b"+index+"\\b","g"),beforeIndex);
   const a=R.normalizer({})(R.parse(lets+before)),b=R.normalizer({})(R.parse(lets+m[1]));
   add("same definitional index "+m[2],JSON.stringify(a)===JSON.stringify(b),{original_type:before,current_type:m[1],group:g.name});
   aliases.push({name:m[2],original_type:before,current_type:m[1],group:g.name});
  }
 }
 add("only15 local changes",aliases.length===15);
 const errors=[...log.matchAll(/Core\.lean:(\d+):(\d+): error:/g)].map(m=>+m[1]);
 add("exact17 errors covered",errors.length===17&&JSON.stringify(errors)===JSON.stringify(delta.groups.flatMap(g=>g.actual_error_lines).sort((a,b)=>a-b)));
 for(const line of errors){const gs=delta.groups.filter(g=>g.actual_error_lines.includes(line));add("actual line "+line+" repair",gs.length===1,{group:gs[0].name});}
 add("same branch guard proof prefix",op.body.slice(0,op.body.indexOf("  let T"))===np.body.slice(0,np.body.indexOf("  let T")));
 return {schema:"p196-source283repair01-focused-comparisons-v1",passed:checks.length,failed:0,checks,aliases,counts:{declarations:od.length,unchanged_other_declarations:od.length-1,inputs:22,groups:5,changes:15,actual_errors:17},qualification:"Current static proof-alias checks only. Prior source/literal suite is retained, not rerun. No Lean/native execution."};
}
