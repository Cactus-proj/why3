#@ use int.Int
#@ use mach.asm.X86

    .text
    .globl  isqrt

isqrt:
#@ assume 0 < rdi < 10000
        xorq    %rax, %rax      # c dans %rax (car return c à la fin)
#@ assert rax = 0
        movq    $1,  %rcx       # s dans %rcx (caller-save)
        jmp     T1
L1:     incq    %rax
        leaq    1(%rcx, %rax, 2), %rcx
T1:
#@ assert rax * rax <= rdi
#@ invariant rcx = (rax + 1) * (rax + 1)
        cmpq    %rdi, %rcx      # s <= n ?
        jle     L1
#@ assert let a = rax in a * a <= rdi < (a+1)*(a+1)
        ret




