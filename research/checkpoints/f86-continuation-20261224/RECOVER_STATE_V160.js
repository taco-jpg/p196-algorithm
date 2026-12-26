function recover(previousCompleteText,currentReceiptsText){
  const state=JSON.parse(previousCompleteText);
  state.version=160;
  state.latest_v160=JSON.parse(currentReceiptsText);
  return JSON.stringify(state,null,2)+"\n";
}
