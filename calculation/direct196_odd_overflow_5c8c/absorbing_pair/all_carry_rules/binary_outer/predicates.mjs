export function binaryOuterReasons(state){
 const [r,p,l,k,j,i,h,g,f,e]=JSON.parse(state),eq=(s,a,b)=>s[0]===a&&s[1]===b;
 const eta=h[1],beta=p[1];
 if(!(eta>=0&&eta<=1&&beta>=0&&beta<=1&&p[0]===0&&p[2]===8+beta&&
   eq(l,1,1)&&eq(k,1,0)&&eq(j,0,0)&&eq(i,1,1)&&h[0]===1&&h[2]===8+eta&&
   eq(g,1,1)&&eq(f,1,1)&&f[2]===0&&eq(e,0,0)))return [];
 const q=2+eta+9*beta;
 return (r[2]>q||q>r[2]+9)?["binary_outer_R_delay_interval"]:[];
}
