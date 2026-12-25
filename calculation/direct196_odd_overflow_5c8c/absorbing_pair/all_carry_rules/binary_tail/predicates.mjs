export function binaryTailReasons(state){
 const [r,p,l,k,j,i,h,g,f,e]=JSON.parse(state),out=[];
 const eq=(s,lo,hi)=>s[0]===lo&&s[1]===hi;
 const terminal=eq(g,1,1)&&eq(f,1,1)&&f[2]===0&&eq(e,0,0);
 if(!terminal)return out;
 if(eq(l,0,1)&&eq(k,1,0)&&eq(j,0,1)&&eq(i,1,0)&&eq(h,0,0)&&h[2]===9&&p[2]<=2)
   out.push("binary_tail_twelve_small_delay");
 const eta=h[1],etaTail=h[0]===1&&eta>=0&&eta<=1&&h[2]===8+eta;
 const sum=r[2]+p[2],twoGrowth=eq(p,1,1);
 const arm0=eq(j,0,0)&&eq(i,1,1),arm1=eq(j,1,0)&&eq(i,0,1);
 if(etaTail&&eq(l,0,0)&&eq(k,0,1)&&twoGrowth&&sum<6+eta){
   if(arm0)out.push("binary_tail_six_eta_delay_sum");
   if(arm1)out.push("binary_tail_complementary_delay_sum");
 }
 if(etaTail&&eq(l,1,1)&&eq(k,1,0)&&arm0&&p[2]<1+eta)
   out.push("binary_tail_outer_one_one_small_delay");
 return out;
}
