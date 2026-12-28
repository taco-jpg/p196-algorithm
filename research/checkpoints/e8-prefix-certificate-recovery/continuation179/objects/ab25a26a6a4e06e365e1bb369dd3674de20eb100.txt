(function VerifyQ14EndpointPrintScope(source, expected) {
 const rows=[], add=(name,pass)=>rows.push({name,pass:!!pass});
 const ns=[...source.matchAll(/^\s*namespace\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 const ends=[...source.matchAll(/^\s*end\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 add("one namespace and matching end",ns.length===1&&JSON.stringify(ns)===JSON.stringify(ends));
 let active=null;const resolved=[];
 for(const line of source.split(/\r?\n/)){
  const begin=/^\s*namespace\s+([A-Za-z0-9_.]+)\s*$/.exec(line);
  const end=/^\s*end\s+([A-Za-z0-9_.]+)\s*$/.exec(line);
  const printed=/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$/.exec(line);
  if(begin){add("namespace opens once",active===null);active=begin[1];}
  else if(end){add("namespace end matches",active===end[1]);active=null;}
  else if(printed){add("print inside active namespace",active===ns[0]);const name=printed[1].includes(".")?printed[1]:active+"."+printed[1];add("print qualified within namespace",name.startsWith(active+".")&&/^[A-Za-z_][A-Za-z0-9_]*$/.test(name.slice(active.length+1)));resolved.push(name);}
  else if(/^\s*#print\b/.test(line))add("no unsupported print command",false);
 }
 add("namespace closed",active===null);add("exact two resolved endpoints",JSON.stringify(resolved)===JSON.stringify(expected)&&resolved.length===2);
 add("distinct endpoints",new Set(resolved).size===resolved.length);
 return {schema:"p196.e8-q14-source03-prepare02-endpoint-print-checks.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,resolved,production_changes:0};
})
