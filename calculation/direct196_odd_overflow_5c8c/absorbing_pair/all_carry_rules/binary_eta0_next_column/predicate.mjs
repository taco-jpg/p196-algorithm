// Match only; no outgoing transition is computed and no rejection is asserted.
export function etaZeroOuter11(state){
 const [r,p,l,k,j,i,h,g,f,e]=JSON.parse(state),eq=(s,a,b)=>s[0]===a&&s[1]===b,beta=p[1];
 return beta>=0&&beta<=1&&p[0]===0&&p[2]===8+beta&&eq(l,1,1)&&eq(k,1,0)&&eq(j,0,0)&&eq(i,1,1)&&eq(h,1,0)&&h[2]===8&&eq(g,1,1)&&eq(f,1,1)&&f[2]===0&&eq(e,0,0);
}
