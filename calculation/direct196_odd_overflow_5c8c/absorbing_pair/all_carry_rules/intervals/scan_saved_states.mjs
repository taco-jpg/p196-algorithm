export function intervalReasons(state){
 const [r,p,l,k]=JSON.parse(state),sum=r[2]+p[2],out=[];
 if(p[0]===1&&p[1]===1&&l[0]<=1&&l[1]===0&&k[1]===1&&sum<4)out.push("high_ports_low_middle_delay_lower");
 if(p[0]===0&&p[1]===0&&l[0]===0&&l[1]===0&&k[1]===0&&sum>4)out.push("low_ports_low_middle_delay_upper");
 if(p[0]===0&&p[1]===0&&l[0]<=1&&l[1]===1&&k[1]===0&&sum>14)out.push("low_ports_high_middle_delay_upper");
 if(p[0]===1&&p[1]===0&&l[0]<=1&&l[1]===0&&k[1]===1&&p[2]<=3&&sum>8)out.push("small_delay_sum_upper");
 return out;
}
