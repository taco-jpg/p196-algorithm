function enumerateEarlierInputPrefix(outputPrefix,growth){
 let traces=[{input:[],low:[0],high:[growth],outputs:[]}];const layerCounts=[];
 for(let j=0;j<outputPrefix.length;j++){
  const next=[];
  for(const t of traces)for(let u=0;u<=18;u++)for(let h=0;h<=1;h++){
   const l=t.low[j],currentHigh=t.high[j],ln=Math.floor((u+l)/10);
   if(Math.floor((u+h)/10)!==currentHigh)continue;
   const out=growth===0?2*u+l+h-10*(ln+currentHigh):
      j===0?(u%10)+1:(u+l)%10+(t.input[j-1]+currentHigh)%10;
   if(out!==outputPrefix[j])continue;
   next.push({input:[...t.input,u],low:[...t.low,ln],high:[...t.high,h],outputs:[...t.outputs,out]});
  }
  traces=next;layerCounts.push(traces.length);
 }
 return{growth,outputPrefix,layerCounts,traces,complete_local_enumeration:true,global_word_realization:false,lean_verified:false};
}