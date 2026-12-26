function z5LiteralChecks(files,data,specs,H) {
 const checks=[],trees=[],parts=[];let rows=0,edges=0;
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,v){checks.push({id,pass:!!v});if(!v)throw Error(id);}
 function readTree(s){let p=0;function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function tok(t){ws();if(s.slice(p,p+t.length)!==t)throw Error("token");p+=t.length;}function node(){ws();if(s.slice(p,p+6)===".empty"){p+=6;return[];}tok("(.node");const a=node();ws();const b=p;while(p<s.length&&s[p]!=="]")p++;p++;const q=JSON.parse(s.slice(b,p)),c=node();tok(")");return a.concat([q],c);}const r=node();ws();if(p!==s.length)throw Error("suffix");return r;}
 for(const [n,spec]of specs.entries()){
  const stages=data[spec.key].stages,level=files["Terminal21TwelfthFive"+spec.label+"Levels.lean.txt"],defs=[...level.matchAll(/^def ([fst]Tree(\d+)) : PrefixTree := (.*)$/gm)];let nr=0,ne=0;
  check(spec.label+"-phases",stages.length===spec.end-20&&stages.every((s,i)=>s.phase===21+i)&&defs.length===stages.length);
  for(let j=0;j<stages.length;j++){
   const s=stages[j],k=spec.initial-Math.floor((s.phase-21)/4),literal=readTree(defs[j][3]),key=s.states.map(q=>q.join(","));
   check(spec.label+"-tree-"+s.phase,Number(defs[j][2])===s.phase&&eq(literal,s.states));
   check(spec.label+"-length-range-"+s.phase,s.states.every(q=>q.length===k&&q.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
   check(spec.label+"-unique-"+s.phase,new Set(key).size===key.length);
   const cmp=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;};
   check(spec.label+"-sorted-"+s.phase,s.states.every((q,i)=>i===0||cmp(s.states[i-1],q)<0));
   if(j){check(spec.label+"-edge-index-"+s.phase,s.edges.every(e=>e.length===3&&e.every(Number.isInteger)&&e[0]>=0&&e[0]<stages[j-1].states.length&&(e[1]===0||e[1]===1)&&e[2]>=0&&e[2]<s.states.length));check(spec.label+"-covered-targets-"+s.phase,new Set(s.edges.map(e=>e[2])).size===s.states.length);}
   else check(spec.label+"-seed-edges",s.edges.length===0);
   nr+=s.states.length;ne+=s.edges.length;trees.push({cover:spec.label,phase:s.phase,rows:s.states.length,row_length:k,edges:s.edges.length,states:H.pin(JSON.stringify(s.states)+"\n"),edge_records:H.pin(JSON.stringify(s.edges)+"\n")});
   if(s.phase<spec.end){const path="Terminal21TwelfthFive"+spec.label+"Step"+s.phase+".lean.txt",ps=[...files[path].matchAll(/^private def (part\d+) : List \(List Nat\) := (.*)$/gm)].map(x=>({name:x[1],rows:JSON.parse(x[2])}));check(path+"-partition",eq(ps.flatMap(x=>x.rows),s.states));ps.forEach((p,i)=>check(path+"-"+p.name,p.name==="part"+String(i).padStart(3,"0")&&p.rows.length>=1&&p.rows.length<=8&&eq(p.rows,s.states.slice(i*8,i*8+8))));parts.push({path,rows:s.states.length,pieces:ps.length});}
  }
  check(spec.label+"-counts",nr===data.counts[n].rows&&ne===data.counts[n].edges&&stages[0].states.length===data.counts[n].seeds);
  check(spec.label+"-empty",stages.at(-1).phase===spec.end&&stages.at(-1).states.length===0);rows+=nr;edges+=ne;
 }
 return{checks,trees,parts,rows,edges,transition_evaluations:0};
}
