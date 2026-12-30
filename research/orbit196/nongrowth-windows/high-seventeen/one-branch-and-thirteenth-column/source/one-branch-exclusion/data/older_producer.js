function enumerateHigh17OneOlderNext(){
 const rows=[];
 for(let k=0;k<=18;k++)for(let kb=0;kb<=1;kb++)for(let jb=0;jb<=1;jb++)for(let cb=0;cb<=1;cb++)for(let bb=0;bb<=1;bb++){
  if(Math.floor((k+kb)/10)!==1)continue;
  const kl=Math.floor(k/10),j=2*k+kb-10*(kl+1);
  if(j<0||j>18||Math.floor((j+jb)/10)!==0)continue;
  const jl=Math.floor((j+1)/10),c=2*j+1+jb-10*jl;
  if(c<0||c>18||Math.floor((c+cb)/10)!==1)continue;
  const cl=Math.floor((c+1)/10),b=2*c+1+cb-10*(cl+1);
  if(b<0||b>18||Math.floor((b+bb)/10)!==0)continue;
  const bl=Math.floor(b/10),f=2*b+bb-10*bl;
  if(![3,4,12,13].includes(f))continue;
  for(const mp of[8,17])for(let m=0;m<=18;m++)for(let mb=0;mb<=1;mb++){
   const ml=mp===8?0:1,mpb=mp===8?0:1,mbi=Math.floor((m+mb)/10),mlo=Math.floor((m+ml)/10);
   if(k+10*(mlo+mpb)!==m+mp+ml+mbi)continue;
   rows.push({previous_m:mp,m,k,j,c,b,f,current_m_low:ml,current_m_back:mbi,after_m_low:mlo,after_m_back:mb,after_back:[kb,jb,cb,bb],after_low:[kl,jl,cl,bl]});
  }
 }
 return{schema:"p196-high17-f11one-older-next-local-v1",status:"DATA_ONLY_NOT_ORBIT_WITNESS",rows};
}