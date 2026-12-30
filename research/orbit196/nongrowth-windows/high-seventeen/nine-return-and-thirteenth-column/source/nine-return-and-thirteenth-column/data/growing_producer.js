function enumerateHigh17ThirteenthGrowing(){
 const rows=[];
 for(const mode of[14,15])for(let f=0;f<=18;f++)for(let fb=0;fb<=1;fb++)for(let ab=0;ab<=1;ab++)for(let eb=0;eb<=1;eb++){
  const fc=Math.floor((f+fb)/10),fl=Math.floor((f+1)/10);
  const a=f+mode+1+fc-10*(fl+1);if(a<0||a>18)continue;
  const ac=Math.floor((a+ab)/10),al=Math.floor(a/10),ap=mode-10;
  const e=a+ap+ac-10*al;if(e<0||e>18)continue;
  const ec=Math.floor((e+eb)/10),el=Math.floor((e+1)/10);
  const d=e+mode+1+ec-10*(el+1);
  if(mode===14?(d<7||d>9):(d<10||d>11))continue;
  rows.push({mode,f,a,e,d,back:[fc,ac,ec],after_back:[fb,ab,eb],after_low:[fl,al,el]});
 }
 return{schema:"p196-high17-thirteenth-growing-local-v1",status:"DATA_ONLY_NOT_ORBIT_WITNESS",rows};
}