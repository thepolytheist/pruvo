# Reference implementation: libxml2. Versions and checksums are pinned in PINS.md;
# tests/pins.rs fails if this file and PINS.md disagree.
ARG BASE_IMAGE=debian:trixie-slim@sha256:8aa5a7bf5a1955bddbe7d74fcdd0b91ab30e74362a8b73af672b0481b35b44a0
FROM ${BASE_IMAGE} AS build
ARG LIBXML2_VERSION=2.15.4
ARG LIBXML2_SHA256=98087fd181d9070724f3fbc65c7377db03038eb92bd882374daff44940138821
RUN apt-get update && apt-get install -y --no-install-recommends \
        build-essential ca-certificates curl pkg-config xz-utils \
    && rm -rf /var/lib/apt/lists/*
WORKDIR /src
RUN curl -fsSLo libxml2.tar.xz \
        "https://download.gnome.org/sources/libxml2/${LIBXML2_VERSION%.*}/libxml2-${LIBXML2_VERSION}.tar.xz" \
    && echo "${LIBXML2_SHA256}  libxml2.tar.xz" | sha256sum -c - \
    && tar xf libxml2.tar.xz --strip-components=1 \
    && ./configure --prefix=/opt/libxml2 --without-python --without-zlib --without-lzma \
    && make -j"$(nproc)" && make install
# The differential-fuzzing contract (canon.c): one document per line in, ok/reject per line out.
COPY canon.c /src/canon.c
RUN cc -O2 -Wall -Werror -o /opt/libxml2/bin/pruvo-canon /src/canon.c \
        -I/opt/libxml2/include/libxml2 -L/opt/libxml2/lib -lxml2

FROM ${BASE_IMAGE}
COPY --from=build /opt/libxml2 /opt/libxml2
ENV PATH=/opt/libxml2/bin:$PATH LD_LIBRARY_PATH=/opt/libxml2/lib
# Run with: docker run --rm --network none -i pruvo-oracle-libxml2 xmllint --noent --nonet -
#       or: docker run --rm --network none -i pruvo-oracle-libxml2 pruvo-canon   (see canon.c)
ENTRYPOINT []
CMD ["xmllint", "--version"]
