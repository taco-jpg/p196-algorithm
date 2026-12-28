function enumerateHigh17OneThirteenthGrowing(){
 const rows=[];
 for(const mode of[3,4,12,13])for(let f=0;f<=18;f++)for(let fb=0;fb<=1;fb++)for(let ab=0;ab<=1;ab++)for(let eb=0;eb<=1;eb++){
  const dp=(mode===3||mode===12)?5:6,ap=dp-1,fpb=mode>=10?1:0;
  const fc=Math.floor((f+fb)/10),fl=Math.floor((f+fpb)/10);
  const a=f+mode+fpb+fc-10*(fl+fpb);if(a<0||a>18)continue;
  const ac=Math.floor((a+ab)/10),al=Math.floor(a/10);
  const e=a+ap+ac-10*al;if(e<0||e>18)continue;
  const ec=Math.floor((e+eb)/10),el=Math.floor(e/10);
  const d=e+dp+ec-10*el;
  if(dp===5?(d<7||d>9):(d<10||d>11))continue;
  rows.push({mode,f,a,e,d,back:[fc,ac,ec],after_back:[fb,ab,eb],after_low:[fl,al,el]});
 }
 return{schema:"p196-high17-one-thirteenth-growing-local-v1",status:"DATA_ONLY_NOT_ORBIT_WITNESS",rows};
}