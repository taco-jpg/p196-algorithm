function enumerateTerminalFourth() {
const out=[];
for(let g=0;g<=17;g++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){
 const h=Math.floor((g+x)/10),e=g+10-9*h-10*Math.floor((g+1)/10),he=Math.floor((e+y)/10),e2=9-9*h;
 const he2=Math.floor((e2+he)/10),b1=2*h+he2,b2=2*e2+he-10*he2,b=2*e+y-10*(Math.floor(e/10)+he);
 const hb=Math.floor((b+z)/10),hb2=Math.floor((b2+hb)/10),d2=2*b2+hb-10*(Math.floor(b2/10)+hb2);
 const d=2*b+Math.floor(b2/10)+z-10*(Math.floor((b+Math.floor(b2/10))/10)+hb);
 if([e,b,d2,d].some(v=>v<0||v>18)||Math.floor((h+he2)/10)!==0||Math.floor((b1+hb2)/10)!==0||d2>9||d>9)continue;
 out.push({g,x,y,z,h,e,he,b2,b,hb,d2,d});
}
return out;
}
