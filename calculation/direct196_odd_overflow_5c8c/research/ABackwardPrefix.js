function enumeratePrefixPreimages(target,overflow){
 const start={low:0,high:overflow,delay:overflow,qs:[],ports:[],outs:[]},all=[];
 function rec(s,i){if(i===target.length){all.push(s);return;}for(let q=0;q<=18;q++){if(i===0&&q===0)continue;for(let h=0;h<=1;h++){if(Math.floor((q+h)/10)!==s.high)continue;const lnext=Math.floor((q+s.low)/10);const out=overflow?(q+s.low)%10+s.delay:2*q+s.low+h-10*(lnext+s.high);if(out!==target[i])continue;rec({low:lnext,high:h,delay:(q+h)%10,qs:[...s.qs,q],ports:[...s.ports,h],outs:[...s.outs,out]},i+1);}}}
 rec(start,0);return all;
}
