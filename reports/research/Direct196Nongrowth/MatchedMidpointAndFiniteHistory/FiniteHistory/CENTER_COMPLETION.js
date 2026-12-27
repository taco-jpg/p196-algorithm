const H=new Function(input.hashSource)(),checks=[];
function ck(n,v){checks.push({name:n,pass:!!v});if(!v)throw Error(n);}
ck("frozen partial graph whole identity",H.textPin(input.graphRaw).git_blob===input.graphPin.git_blob);
const g=JSON.parse(input.graphRaw),prefixes=input.prefixes,rows=["X","W","V","S","M","K","J","C","B","F","A","E","D"],clocks=[1,0,0,0,1,0,0,0,0,1,1,1];
function pathTo(u){const rev=[u];while(g.parents[u]){u=g.parents[u].from;rev.push(u);}return rev.reverse();}
function step(q){const carry=[0],digits=[];for(const a of q){digits.push((a+carry.at(-1))%10);carry.push(Math.floor((a+carry.at(-1))/10));}const grow=carry.at(-1);if(grow)digits.push(grow);return {q:q.slice(),carry,digits,grow,next:digits.map((v,i)=>v+digits[digits.length-1-i])};}
function adm(q){return q.length>0&&q[0]>0&&q.every((v,i)=>v>=0&&v<=18&&v===q[q.length-1-i]&&(i!==q.length-1-i||v%2===0));}
function realizer(q){const ds=Array(q.length).fill(0);for(let i=0;i<q.length;i++){const j=q.length-1-i;if(i>j)break;if(i===j)ds[i]=q[i]/2;else{ds[i]=Math.min(9,q[i]);ds[j]=q[i]-ds[i];}}return ds;}
function fromDigits(ds){let n=0n;for(let i=ds.length-1;i>=0;i--)n=n*10n+BigInt(ds[i]);return n;}
function reverse(n){return BigInt(n.toString().split("").reverse().join(""));}
function numCols(n){const ds=n.toString().split("").reverse().map(Number);return ds.map((x,i)=>x+ds[ds.length-1-i]);}
const candidates=[],attempts=[],witnesses=[];
for(let ei=0;ei<g.edges.length;ei++){const[u,v]=g.edges[ei],a=g.states[u],b=g.states[v];if(b[0]%2!==0||b[2]!==a[1]||![1,2,3,4].every(r=>b[3*r+1]===b[3*r+2])||![3,12].includes(b[12]))continue;
 const ids=pathTo(u).concat(v),root=ids[0],trace=g.seedTraces.find(t=>t.state===root);if(!trace)throw Error("missing seed");
 const center=7+ids.length-1,seedRow=input.seedRows[trace.old_row];if(!seedRow)throw Error("missing full seed row");
 candidates.push({edge:ei,seed:root,old_row:trace.old_row,center,N:2*center+2,current_width:2*center+6});
 for(let pi=0;pi<prefixes.length;pi++){const left=prefixes[pi].concat(seedRow.six.X6,ids.map(id=>g.states[id][0]));ck("left center index "+ei+"/"+pi,left.length===center+1);
 const x=left.concat(left.slice(0,-1).reverse());let q=x;const history=[];let clockOK=true;
 for(let r=0;r<13;r++){const z=step(q);history.push(z);if(r<12&&z.grow!==clocks[r])clockOK=false;q=z.next;}
 const fixed=input.fixed_prefixes;const prefixOK=Object.entries(fixed).every(([name,p])=>JSON.stringify(history[rows.indexOf(name)].q.slice(0,p.length))===JSON.stringify(p));
 const downstream=history[12].q,guard=history[4].q[6]===trace.M6&&[3,12].includes(history[4].q[6])&&history[9].q[5]===6&&history[5].q[5]===12;
 const allAdm=history.every(z=>adm(z.q));attempts.push({edge:ei,prefix:pi,clockOK,prefixOK,guard,allAdm,current_prefix:downstream.slice(0,12)});
 if(clockOK&&prefixOK&&guard&&allAdm){const ds=realizer(x);let number=fromDigits(ds);ck("initial positive realization",number>0n&&JSON.stringify(numCols(number))===JSON.stringify(x));const numbers=[];
 for(let r=0;r<13;r++){numbers.push(number.toString());ck("exact integer row "+ei+"/"+pi+"/"+r,JSON.stringify(numCols(number))===JSON.stringify(history[r].q));if(r<12)number+=reverse(number);}
 witnesses.push({edge:ei,prefix_index:pi,seed_trace:trace,path_state_ids:ids,center,N:2*center+2,current_width:downstream.length,initial_digits_little_endian:ds,integers:numbers,rows:history.map((z,i)=>({name:rows[i],q:z.q,carry:z.carry,grow:z.grow})),first_K_non_nine:history[5].q.findIndex((v,i)=>i>=7&&v!==9),qualification:"An explicit finite 12-step reverse-add history from a constructed positive integer, not from196."});
 if(witnesses.length>=input.max_witnesses)break;}
 }if(witnesses.length>=input.max_witnesses)break;}
return {schema:"p196-group3-finite-center-completion-v1",status:witnesses.length?"EXPLICIT_FINITE_HISTORY_DATA":"NO_WITNESS_IN_INSPECTED_PARTIAL_GRAPH",checks,candidate_count:candidates.length,attempt_count:attempts.length,candidates,attempts,witnesses,partial_graph_reused:input.graphPin,old_graph_reexecuted:false,search_scope:"Only center-compatible endings of saved parent paths in the existing partial graph; not all widths or all graph paths.",qualification:["No196 reachability is asserted.","All13 folded rows are recomputed once from each finite X word; successful witness is independently checked using integer reverse-add.","The graph remains partial; no global nonexistence result follows if no witness is found.","New finite witness requires Lean formalization and native verification."]};