function createPrefixTransducer(){
 const initial=h=>({overflow:h,low:0,high:h,delay:h===0?-1:1,started:false});
 const next=(s,x,b)=>({overflow:s.overflow,low:Math.floor((x+s.low)/10),high:b,delay:s.overflow===0?-1:(x+b)%10,started:true});
 const emit=(s,x,b)=>s.overflow===0?(x+s.low)%10+(x+b)%10:(x+s.low)%10+Math.max(s.delay,0);
 const choices=(s,y)=>{const out=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){if(!s.started&&x===0)continue;if(Math.floor((x+b)/10)!==s.high||emit(s,x,b)!==y)continue;out.push({x,state:next(s,x,b)});}return out;};
 return {initial,next,emit,choices};
}

