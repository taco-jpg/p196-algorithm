function enumerateHigh17OneHighTail(){
 const rows=[];
 for(let k=0;k<=18;k++)for(let kb=0;kb<=1;kb++)for(let jb=0;jb<=1;jb++)for(let cb=0;cb<=1;cb++)for(let bb=0;bb<=1;bb++){
  if(Math.floor((k+kb)/10)!==1)continue;
  const kl=Math.floor((k+1)/10),j=2*k+1+kb-10*(kl+1);
  if(j<0||j>18||Math.floor((j+jb)/10)!==1)continue;
  const jl=Math.floor(j/10),c=2*j+jb-10*(jl+1);
  if(c<0||c>18||Math.floor((c+cb)/10)!==1)continue;
  const cl=Math.floor((c+1)/10),b=2*c+1+cb-10*(cl+1);
  if(b<0||b>18)continue;
  const bc=Math.floor((b+bb)/10),bl=Math.floor(b/10),f=2*b+bb-10*(bl+bc);
  if(f<0||f>18)continue;
  for(const mp of[4,13])for(let m=0;m<=18;m++)for(let mb=0;mb<=1;mb++){
   const ml=mp===4?0:1,mpb=mp===4?0:1,mc=Math.floor((m+mb)/10),mlo=Math.floor((m+ml)/10);
   if(k+10*(mlo+mpb)!==m+mp+ml+mc)continue;
   rows.push({mp,m,k,j,c,b,f,ml,mc,mlo,mb,bc,after_back:[kb,jb,cb,bb],after_low:[kl,jl,cl,bl]});
  }
 }
 return{schema:"p196-high17-one-high-tail-local-v1",status:"DATA_ONLY_NOT_ORBIT_WITNESS",rows};
}