function makeRawColumnChoices(){
 const cache=new Map();let queries=0,pairs=0;return{growth:[0,0,0,1,1,0,0,0,1],choices(code,h,y){const key=code+":"+h+":"+y;if(cache.has(key))return cache.get(key);queries++;const low=Math.floor(code%4/2),high=code%2,delay=Math.floor((code%64)/4)-1,out=[];
 for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){pairs++;if(code<64&&x===0)continue;if(Math.floor((x+b)/10)!==high)continue;const emit=h?((x+low)%10+Math.max(0,delay)):((x+low)%10+(x+b)%10);if(emit!==y)continue;const next=64+4*(h?(x+b)%10+1:0)+2*Math.floor((x+low)/10)+b;out.push([x,next]);}cache.set(key,out);return out;},stats(){return{queries,pairs};}};
}
