export function recover(previousCompleteText, currentReceiptsText) {
  const state = JSON.parse(previousCompleteText);
  state.current_checkpoint_version = 139;
  state.latest_v139 = JSON.parse(currentReceiptsText);
  return JSON.stringify(state, null, 2) + "\n";
}
