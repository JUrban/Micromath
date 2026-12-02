"use strict";

document.addEventListener("click", event => {
  const link = event.target.closest("a.symbol");
  if (!link || event.defaultPrevented || event.button !== 0 ||
      event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;

  const definition = document.getElementById(link.hash.slice(1));
  if (!definition) return;

  if (location.hash !== link.hash) history.pushState(null, "", link.hash);
  event.preventDefault();

  const disclosure = definition.closest("details");
  if (disclosure) disclosure.open = true;

  definition.focus({ preventScroll: true });
  const { top } = definition.getBoundingClientRect();
  if (top < 0 || top >= document.documentElement.clientHeight) {
    definition.scrollIntoView({ block: "start" });
  }

  // Restart the CSS highlight when the same link is activated again.
  const highlight = definition.getAnimations({ subtree: true }).find(
    animation => animation.animationName === "definition-highlight"
  );
  if (highlight) highlight.currentTime = 0;
});
