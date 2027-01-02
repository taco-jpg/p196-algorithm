// Independent literal checks for two exact parity phases of the new F antecedent.
// No seed search or horizon inference.
function realize(q,c) {
  const h=q.map(x=>Math.min(9,x)),l=q.map(x=>Math.max(0,x-9));
  return BigInt(h.join("")+String(c)+l.reverse().join(""));
}
function reverse(n) { return BigInt([...n.toString()].reverse().join("")); }
function step(n) { return n+reverse(n); }
function folded(n) {
  const d=[...String(n)].map(Number);
  return {q:Array.from({length:Math.floor(d.length/2)},(_,i)=>d[i]+d[d.length-1-i]),c:d.length%2?d[Math.floor(d.length/2)]:null};
}
function check(log) {
  let total=0;
  for(const [u,i,j] of [[1,6,4],[2,6,3],[11,4,6],[12,2,7]]) {
    const eps=Number(u%2===0),q=[(10+i)/2,(j-eps)/2];
    let cut=eps;
    for(let t=0;t<u;t++){q.push(cut===0?0:10,4);cut=1-cut;}
    q.push(10);
    if(cut!==1) throw Error("terminal cut");
    const P=realize(q,4),N=step(P),W=step(N),Y=step(W),k=i+j-9;
    const target=[10+i,j,...Array.from({length:2*u+1},(_,x)=>x%2?9:0)];
    const y=BigInt(`${i+2}${k}${j}${"9".repeat(4*u+2)}${j+1}${k}${i+1}`);
    const widths=[P,N,W,Y].map(n=>String(n).length);
    if(JSON.stringify(folded(N))!==JSON.stringify({q:target,c:9})||Y!==y||
      [P,N,W,Y].some(n=>n===reverse(n))||
      widths[1]!==widths[0]||widths[2]!==widths[1]+1||widths[3]!==widths[2])
      throw Error("literal FGF mismatch");
    total+=3;
    log(`PASS u=${u}, i=${i}, j=${j}, widths=${widths}`);
  }
  log(`PASS ${total} actual transitions, 16 safe rows`);
}
check(console.log);
