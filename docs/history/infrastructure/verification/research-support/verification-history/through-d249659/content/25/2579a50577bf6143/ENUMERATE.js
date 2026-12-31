
const ng=(x,l,h,y,a,b)=>a===Math.floor((x+l)/10)&&h===Math.floor((x+b)/10)&&y+10*(a+h)===2*x+l+b;
const joint=[];
for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(ng(x,1,0,9,a,b))
for(let z=0;z<=18;z++)for(let c=0;c<2;c++)for(let e=0;e<2;e++)if(ng(z,a,b,0,c,e))
joint.push({q3:x,low4:a,far4:b,q4:z,low5:c,far5:e});
const output=[7,6,13,4,0],growing=[];
function walk(i,source,low,far){
 const prev=source[source.length-1],hi=far[far.length-1];
 if(i===5){for(let r=0;r<2;r++)if(Math.floor((prev+r)/10)===hi)growing.push({source,far:[...far,r]});return;}
 for(let x=0;x<=18;x++)for(let r=0;r<2;r++)
 if(Math.floor((prev+r)/10)===hi&&output[i]===(x+low)%10+(prev+r)%10)
 walk(i+1,[...source,x],Math.floor((x+low)/10),[...far,r]);
}
walk(1,[16],1,[1]);
return{joint_ng_nine_then_zero:joint,same_growing_7_6_13_4_0:growing};
