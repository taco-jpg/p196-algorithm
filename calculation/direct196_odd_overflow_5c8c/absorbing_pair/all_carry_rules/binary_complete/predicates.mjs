function binaryDoubleOneZeroReasons(state){
 const [r,p,l,k,j,i,h,g,f,e]=JSON.parse(state),eq=(s,a,b)=>s[0]===a&&s[1]===b;
 return eq(l,1,0)&&eq(k,1,0)&&eq(j,0,0)&&eq(i,1,0)&&eq(h,0,0)&&h[2]===9&&
 eq(g,1,1)&&eq(f,1,1)&&f[2]===0&&eq(e,0,0)
 ?["binary_double_one_zero_impossible"]:[];
}
function binaryFurtherReasons(state){
 const [r,p,l,k,j,i,h,g,f,e]=JSON.parse(state),eq=(s,a,b)=>s[0]===a&&s[1]===b,out=[];
 const tail=eq(h,0,0)&&h[2]===9&&eq(g,1,1)&&eq(f,1,1)&&f[2]===0&&eq(e,0,0);
 if(!tail)return out;
 if(eq(l,0,1)&&eq(k,0,1)&&eq(j,1,0)&&eq(i,0,0)&&eq(p,1,0)&&p[2]===9&&r[2]>5)
  out.push("binary_fifteen_R_delay_upper");
 if(eq(l,0,0)&&eq(k,0,1)&&eq(j,1,1)&&eq(i,1,0)&&eq(p,1,1)&&r[2]+p[2]<7)
  out.push("binary_seven_delay_sum_lower");
 return out;
}

export {binaryDoubleOneZeroReasons,binaryFurtherReasons};
