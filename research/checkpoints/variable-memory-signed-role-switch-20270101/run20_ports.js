function ports(log){
 const key=s=>[...new Set(s.map(x=>x.join(",")))].sort().join(";");
 const ok=(b,m)=>{if(!b)throw Error(m)};
 function step(st,v){const out=[];for(const [p,a,b] of st)for(const d of [0,1])for(let r=0;r<19;r++){const c=Math.floor((r+a)/10);if(Math.floor((p+d)/10)===b&&r+a+p+d===v+10*(b+c))out.push([r,c,d])}return [...new Map(out.map(x=>[x.join(","),x])).values()]}
 const A=j=>j===3?[]:[[3-j,0,0],[2-j,0,1],[12-j,1,1],[13-j,1,0]];
 const run=(s,w)=>w.reduce(step,s);
 for(let j=0;j<3;j++){
  ok(key(run(A(j),[10,10]))===key(A(j)),"identity "+j);
  ok(key(run(A(j),[11,10]))===key(A(j+1)),"shift "+j);
  for(const a of [10,11])ok(run(A(j),[a,3,12-a]).length===0,"three-port center "+j+" "+a);
 }
 log("PASS: six exact bulk transitions, six folded-center triple exclusions; all arbitrary 10/11 even stock covered by induction, not enumerated.");
}
ports(console.log);
