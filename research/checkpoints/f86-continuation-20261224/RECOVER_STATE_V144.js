export function recover(previousCompleteText,currentReceiptsText) {
  const state=JSON.parse(previousCompleteText);
  state.current_checkpoint_version=144;
  state.latest_v144=JSON.parse(currentReceiptsText);
  return JSON.stringify(state,null,2)+"\n";
}
