function gstep(states,q) {
  const out=new Map();
  for(const [c,h,H] of states) {
    const a=q-H;
    if(a<0||a>9)continue;
    for(let x=0;x<2;x++)for(let y=0;y<2;y++){
      const J=a-c+y+10*x-10*h,t=a+10*x-c;
      if(J>=0&&J<=9&&t>=0&&t<=18)out.set(`${x}${y}${J}`,[x,y,J]);
    }
  }
  return [...out.values()].sort((a,b)=>a.join("").localeCompare(b.join("")));
}

function gword(S,b){for(const q of b)S=gstep(S,q);return S;}

function fstep(c,h,q){
 const out=[];
 for(let x=0;x<2;x++)for(let y=0;y<2;y++){
  const d=c-y-10*x+10*h;
  if((q+d)%2)continue;
  const a=(q+d)/2,b=q-a,t=a+10*x-c;
  if(a>=0&&a<=9&&b>=0&&b<=9&&t>=0&&t<=18)out.push([x,y,t]);
 }
 return out;
}

function fword(c,h,b){
 const raw=[];
 for(const q of b){const out=fstep(c,h,q);if(out.length!==1)throw Error("not unique");let t;[c,h,t]=out[0];raw.push(t);}
 return {port:[c,h],raw};
}

function main(){
 const eq=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(JSON.stringify({a,b}));};
 const I=[[0,1,1]],S=[[1,0,0],[1,1,1]];
 let checks=0;
 for(let q=0;q<=18;q++)if(q!==9)for(let c=0;c<=1;c++)for(let h=0;h<=1;h++){
   const o=fstep(c,h,q);
   for(const [x,y] of o){eq((x+y+c+h)%2,q%2);checks++;}
 }
 eq(fword(0,0,[4,7,12,4,2]).port,[1,0]);
 eq(fword(1,0,[4,12,4,2]).port,[1,0]);
 eq(fword(1,0,[2]).port,[0,1]);
 eq(fword(0,1,[5,2,5,2]).port,[0,1]);
 eq(fstep(0,1,0),[[1,0,10]]);
 eq(fstep(1,0,0),[]);
 checks+=6;
 eq(gword(I,[4,7,12,4]),[]);checks++;
 for(const x of [10,12,14]){
   const v=x/2;
   eq(gword(I,[4,x,4]),[]);
   eq(fword(0,0,[4,x,4,2]),{port:[0,0],raw:[2,v,2,1]});
   eq(fword(0,0,[5,14-x,5,2]),{port:[0,0],raw:[2,17-v,2,1]});
   eq(gword(I,[2,v,2,1]),[]);
   const block=fword(0,0,[2,v,2,1]).raw;
   eq(gword(I,block),v===5?S:[]);
   checks+=5;
 }
 for(const v of [5,6,7,10,11,12]){
  eq(gword(S,fword(0,0,[2,v,2,1]).raw),[]);checks++;
 }
 eq(fstep(0,0,1),[[0,1,0]]);checks++;
 if(typeof console!=="undefined")console.log("finite local table checks",checks);
 return checks;
}
main();
