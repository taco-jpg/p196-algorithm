return function(inputs,H){
 const tests=[];const add=(name,pass,detail)=>tests.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const words=[[10,15,9,8,8,12],[10,15,9,8,17,12],[10,15,9,8,8,12,9],[10,15,9,8,17,12,9]];
 const eq=(a,b)=>Array.isArray(a)&&a.length===b.length&&a.every((x,i)=>x===b[i]);
 const pre=(a,b)=>Array.isArray(a)&&a.length>=b.length&&b.every((x,i)=>a[i]===x);
 const treeWords=s=>[...s.matchAll(/\.node\s+\d+\s+\[([0-9,\s]+)\]\s+\d+/g)].map(m=>m[1].split(",").map(x=>Number(x.trim())));
 const rows=[];
 for(const [name,count,width] of [["cache102",102,6],["cache338",338,6],["cache31",31,7]]){
  const input=inputs[name],j=JSON.parse(input.body),tree=treeWords(j.leanTree);
  add(name+" identity",JSON.stringify(H.ident(input.body))===JSON.stringify(input.identity));
  add(name+" node count",j.nodes.length===count);
  add(name+" exact row widths",j.nodes.every(n=>n.word.length===width));
  add(name+" finite coefficient data",j.nodes.every(n=>n.word.every(x=>Number.isSafeInteger(x)&&x>=0&&x<=18)));
  add(name+" unique rows",new Set(j.nodes.map(n=>JSON.stringify(n.word))).size===count);
  add(name+" tree row count",tree.length===count);
  add(name+" tree and cache rows exact",JSON.stringify(tree.map(JSON.stringify).sort())===JSON.stringify(j.nodes.map(n=>JSON.stringify(n.word)).sort()));
  const row={name,identity:input.identity,node_count:count,width,words:[]};
  for(const word of words){
   const hits={nodes:[],seeds:[],edges:[],blocked:[],all:[],comparison:[],tree:[],prefix_nodes:[],bad_prefix:[]};
   j.nodes.forEach((n,i)=>{
    if(eq(n.word,word))hits.nodes.push("/nodes/"+i+"/word");
    if(pre(n.word,word))hits.prefix_nodes.push("/nodes/"+i+"/word");
    for(const k of ["edges","blocked","all"])(n[k]||[]).forEach((v,z)=>{if(eq(v,word))hits[k].push("/nodes/"+i+"/"+k+"/"+z);});
   });
   (j.seeds||[]).forEach((v,i)=>{if(eq(v,word))hits.seeds.push("/seeds/"+i);});
   (j.comparison||[]).forEach((v,i)=>{if(eq(v.word,word))hits.comparison.push("/comparison/"+i+"/word");});
   (j.bad||[]).forEach((v,i)=>{if(pre(word,v))hits.bad_prefix.push("/bad/"+i);});
   tree.forEach((v,i)=>{if(eq(v,word))hits.tree.push(i);});
   for(const [k,v] of Object.entries(hits))add(name+" "+JSON.stringify(word)+" "+k+" no match",v.length===0);
   row.words.push({word,hits});
  }
  rows.push(row);
 }
 const cert=inputs.certificate;
 add("certificate identity",JSON.stringify(H.ident(cert.body))===JSON.stringify(cert.identity));
 add("certificate source status preserved",cert.body.includes("SOURCE_ONLY_UNCOMPILED"));
 const ct=treeWords(cert.body);
 add("certificate has 31 exact tree rows",ct.length===31);
 add("certificate tree equals stored31",JSON.stringify(ct.map(JSON.stringify).sort())===JSON.stringify(JSON.parse(inputs.cache31.body).nodes.map(n=>JSON.stringify(n.word)).sort()));
 for(const word of words)add("certificate exact node absent "+JSON.stringify(word),!ct.some(v=>eq(v,word)));
 const seedDef=cert.body.slice(cert.body.indexOf("def neutralSevenSeeds"),cert.body.indexOf("theorem neutral_seven_seed_mem"));
 const seeds=[...seedDef.matchAll(/\[([0-9,\s]+)\]/g)].map(m=>m[1].split(",").map(x=>Number(x.trim())));
 add("six public seed words",seeds.length===6);
 for(const word of words)add("public seed absent "+JSON.stringify(word),!seeds.some(v=>eq(v,word)));
 const header=cert.body.slice(cert.body.indexOf("theorem neutral_seven_backward_path_bound"),cert.body.indexOf(" := by",cert.body.indexOf("theorem neutral_seven_backward_path_bound")));
 add("full path contract retained",header.includes("(member : w∈neutralSevenSeeds)")&&header.includes("(path : BackPath FilteredEdge n w z) : n≤3"));
 return {schema:"p196-q617-fixed-cache-reuse-check-v1",status:"BOUNDED_NO_MATCH_DATA_ONLY",words,rows,certificate:{identity:cert.identity,public_seeds:seeds,public_theorem_header:header,guard:"Every FilteredEdge requires LongCompatible and predecessor.take 3 outside the original FixedZeroAbsentHeads.",scope:"The public theorem is a finite backward-path bound. No actual196 age or canonical-width transport is supplied by this file."},tests,checked:tests.length,passed:tests.filter(t=>t.pass).length,failed:tests.filter(t=>!t.pass),qualification:"Only the four named immutable artifacts and their stored rows/seeds/edges/blocked lists were inspected. No generator, inverse classifier, expansion, certificate proof or native execution was run. This is not a global absence claim and does not exclude the actual q6=17 branch."};
};