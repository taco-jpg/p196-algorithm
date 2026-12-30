function enumerateHigh17OneOlderThirteenth(){
 const rows=[],modes=[{f12:3,back:[0,1,0,1],f13:[4,5,6,13,14,15]},{f12:4,back:[0,1,1,0],f13:[4,5,13,14]},{f12:12,back:[1,1,1,0],f13:[4,5,6,13,14,15]},{f12:13,back:[1,1,1,1],f13:[4,5,13,14]}];
 for(const mode of modes)for(let k=0;k<=18;k++)for(let kb=0;kb<=1;kb++)for(let jb=0;jb<=1;jb++)for(let cb=0;cb<=1;cb++)for(let bb=0;bb<=1;bb++){
  if(Math.floor((k+kb)/10)!==mode.back[0])continue;
  const kl=Math.floor((k+1)/10),j=2*k+1+kb-10*(kl+mode.back[0]);
  if(j<0||j>18||Math.floor((j+jb)/10)!==mode.back[1])continue;
  const jl=Math.floor(j/10),c=2*j+jb-10*(jl+mode.back[1]);
  if(c<0||c>18||Math.floor((c+cb)/10)!==mode.back[2])continue;
  const cl=Math.floor((c+1)/10),b=2*c+1+cb-10*(cl+mode.back[2]);
  if(b<0||b>18||Math.floor((b+bb)/10)!==mode.back[3])continue;
  const bl=Math.floor(b/10),f=2*b+bb-10*(bl+mode.back[3]);
  if(!mode.f13.includes(f))continue;
  for(const mp of[4,13])for(let m=0;m<=18;m++)for(let mb=0;mb<=1;mb++){
   const ml=mp===4?0:1,mpb=mp===4?0:1,mbi=Math.floor((m+mb)/10),mlo=Math.floor((m+ml)/10);
   if(k+10*(mlo+mpb)!==m+mp+ml+mbi)continue;
   rows.push({f12:mode.f12,previous_m:mp,m,k,j,c,b,f,current_m_back:mbi,after_m_low:mlo,after_m_back:mb,after_back:[kb,jb,cb,bb],after_low:[kl,jl,cl,bl]});
  }
 }
 return{schema:"p196-high17-f11one-older-thirteenth-local-v1",status:"DATA_ONLY_NOT_ORBIT_WITNESS",rows};
}